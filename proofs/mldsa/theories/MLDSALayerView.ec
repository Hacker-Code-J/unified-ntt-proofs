(* Integer-control view; source equivalence is proved separately. *)
require import AllCore IntDiv.
from Jasmin require import JModel_x86.
require import BArray1024 MLDSARefTarget.
module MLDSALayerView = {
  proc block(rp:BArray1024.t, start:int, len:int, zeta_word:W32.t)
    : BArray1024.t * int = {
    var j,limit:int;
    var t64,zeta_0:W64.t;
    var t,left_0:W32.t;
    j <- start;
    limit <- start+len;
    while (j<limit) {
    t64 <-
    (sigextu64
    (BArray1024.get32 rp
    (j+len)));
    zeta_0 <- (sigextu64 zeta_word);
    t64 <- (t64 * zeta_0);
    t <@ MLDSARefTarget.M.__montgomery_reduce (t64);
    left_0 <- (BArray1024.get32 rp j);
    left_0 <- (left_0 - t);
    rp <-
    (BArray1024.set32 rp
    (j+len) left_0);
    left_0 <- (BArray1024.get32 rp j);
    left_0 <- (left_0 + t);
    rp <-
    (BArray1024.set32 rp j left_0);
    j <- j+1;
    }
    return (rp,j);
  }
  proc layer(rp:BArray1024.t, zetasctr:int, len:int, blocks:int)
    : BArray1024.t * int = {
    var round,start,stop:int;
    var zeta_word:W32.t;
    round <- 0;
    while (round<blocks) {
      zetasctr <- zetasctr+1;
      start <- 2*len*round;
      zeta_word <- BArray1024.get32 MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R zetasctr;
      (rp,stop) <@ block(rp,start,len,zeta_word);
      round <- round+1;
    }
    return (rp,zetasctr);
  }
}.
