(* M20 R1 adapter: verification view of HAETAE _poly_invntt.
   block copies the actual innermost loop statement by statement; layer
   replaces the actual start-driven loop by an explicit round counter; full
   performs the eight layers as explicit calls followed by the actual final
   scaling loop. HAETAEInverseSource proves equivalence with the original. *)
require import AllCore IntDiv.
from Jasmin require import JModel_x86.
require import BArray1024 HpolyProductTarget.

module HAETAEInverseView = {
  proc block(rp:BArray1024.t, start:int, len:int, zeta_0:W32.t)
    : BArray1024.t * int = {
    var j,cmp,offset:int;
    var t,s,coeff:W32.t;
    j <- start;
    cmp <- start;
    cmp <- cmp + len;
    while (j < cmp) {
      t <- BArray1024.get32 rp j;
      offset <- j;
      offset <- offset + len;
      coeff <- BArray1024.get32 rp offset;
      s <- t;
      s <- s + coeff;
      rp <- BArray1024.set32 rp j s;
      t <- t - coeff;
      t <@ HpolyProductTarget.M.__fqmul(zeta_0, t);
      rp <- BArray1024.set32 rp offset t;
      j <- j + 1;
    }
    return (rp, j);
  }

  proc layer(rp:BArray1024.t, zetasctr:int, len:int, blocks:int)
    : BArray1024.t * int = {
    var round,start,stop:int;
    var zeta_0:W32.t;
    round <- 0;
    while (round < blocks) {
      start <- 2 * len * round;
      zeta_0 <- BArray1024.get32 HpolyProductTarget.jzetas_inv zetasctr;
      zetasctr <- zetasctr + 1;
      (rp, stop) <@ block(rp, start, len, zeta_0);
      round <- round + 1;
    }
    return (rp, zetasctr);
  }

  proc scale(rp:BArray1024.t) : BArray1024.t = {
    var j:int;
    var zeta_0,coeff,t:W32.t;
    zeta_0 <- BArray1024.get32 HpolyProductTarget.jzetas_inv 255;
    j <- 0;
    while (j < 256) {
      coeff <- BArray1024.get32 rp j;
      t <@ HpolyProductTarget.M.__fqmul(zeta_0, coeff);
      rp <- BArray1024.set32 rp j t;
      j <- j + 1;
    }
    return rp;
  }

  proc full(rp:BArray1024.t) : BArray1024.t = {
    var c:int;
    (rp, c) <@ layer(rp, 0, 1, 128);
    (rp, c) <@ layer(rp, c, 2, 64);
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
