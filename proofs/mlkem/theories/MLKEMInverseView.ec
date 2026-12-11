(* M20 R2 adapter: verification view of ML-KEM ref _poly_invntt.
   block copies the innermost loop statement by statement; layer uses an
   explicit round counter and an integer twiddle counter; full performs the
   seven layers as explicit calls followed by the final scaling loop. *)
require import AllCore IntDiv.
from Jasmin require import JModel_x86.
require import BArray256 BArray512 R2Target.

module MLKEMInverseView = {
  proc block(rp:BArray512.t, start:int, len:int, zeta_0:W16.t) : BArray512.t * int = {
    var j,cmp,offset:int;
    var t,s,m:W16.t;
    j <- start;
    cmp <- start;
    cmp <- cmp + len;
    while (j < cmp) {
      t <- BArray512.get16 rp j;
      offset <- j;
      offset <- offset + len;
      s <- BArray512.get16 rp offset;
      m <- s;
      m <- m + t;
      m <@ R2Target.M.__barrett_reduce(m);
      rp <- BArray512.set16 rp j m;
      t <- t - s;
      t <@ R2Target.M.__fqmul(t, zeta_0);
      rp <- BArray512.set16 rp offset t;
      j <- j + 1;
    }
    return (rp, j);
  }

  proc layer(rp:BArray512.t, zetasctr:int, len:int, blocks:int) : BArray512.t * int = {
    var round,start,stop:int;
    var zeta_0:W16.t;
    round <- 0;
    while (round < blocks) {
      start <- 2 * len * round;
      zeta_0 <- BArray256.get16 R2Target.jzetas_inv zetasctr;
      zetasctr <- zetasctr + 1;
      (rp, stop) <@ block(rp, start, len, zeta_0);
      round <- round + 1;
    }
    return (rp, zetasctr);
  }

  proc scale(rp:BArray512.t) : BArray512.t = {
    var j:int;
    var zeta_0,t:W16.t;
    zeta_0 <- BArray256.get16 R2Target.jzetas_inv 127;
    j <- 0;
    while (j < 256) {
      t <- BArray512.get16 rp j;
      t <@ R2Target.M.__fqmul(t, zeta_0);
      rp <- BArray512.set16 rp j t;
      j <- j + 1;
    }
    return rp;
  }

  proc full(rp:BArray512.t) : BArray512.t = {
    var c:int;
    (rp, c) <@ layer(rp, 0, 2, 64);
    (rp, c) <@ layer(rp, c, 4, 32);
    (rp, c) <@ layer(rp, c, 8, 16);
    (rp, c) <@ layer(rp, c, 16, 8);
    (rp, c) <@ layer(rp, c, 32, 4);
    (rp, c) <@ layer(rp, c, 64, 2);
    (rp, c) <@ layer(rp, c, 128, 1);
    rp <@ scale(rp);
    return rp;
  }
}.
