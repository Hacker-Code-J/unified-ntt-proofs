(* Generated verification view; no native stage function is asserted. *)
require import AllCore IntDiv.
from Jasmin require import JModel_x86.
require import BArray1024 HpolyTarget.

module HAETAEStageView = {
  proc prefix(rp:BArray1024.t) : BArray1024.t * int * int = {

    var zetasp:BArray1024.t;
    var zeta_0:W32.t;
    var s:W32.t;
    var coeff:W32.t;
    var t:W32.t;
    var zetasctr:int;
    var len:int;
    var start:int;
    var j:int;
    var cmp:int;
    var offset:int;
    zetasp <- witness;
    zetasp <- HpolyTarget.jzetas;
    zetasctr <- 0;
    len <- 128;
    
      start <- 0;
      while ((start < 256)) {
        zetasctr <- (zetasctr + 1);
        zeta_0 <- (BArray1024.get32 zetasp zetasctr);
        j <- start;
        cmp <- start;
        cmp <- (cmp + len);
        while ((j < cmp)) {
          s <- (BArray1024.get32 rp j);
          offset <- j;
          offset <- (offset + len);
          coeff <- (BArray1024.get32 rp offset);
          t <@ HpolyTarget.M.__fqmul (zeta_0, coeff);
          coeff <- s;
          coeff <- (coeff - t);
          rp <- (BArray1024.set32 rp offset coeff);
          s <- (s + t);
          rp <- (BArray1024.set32 rp j s);
          j <- (j + 1);
        }
        start <- j;
        start <- (start + len);
      }
      len <- (len `|>>` 1);
    
    return (rp, zetasctr, len);
  }
  proc suffix(rp:BArray1024.t, zetasctr:int, len:int) : BArray1024.t = {

    var zetasp:BArray1024.t;
    var zeta_0:W32.t;
    var s:W32.t;
    var coeff:W32.t;
    var t:W32.t;
    var start:int;
    var j:int;
    var cmp:int;
    var offset:int;
    zetasp <- witness;
    zetasp <- HpolyTarget.jzetas;
    while ((0 < len)) {
      start <- 0;
      while ((start < 256)) {
        zetasctr <- (zetasctr + 1);
        zeta_0 <- (BArray1024.get32 zetasp zetasctr);
        j <- start;
        cmp <- start;
        cmp <- (cmp + len);
        while ((j < cmp)) {
          s <- (BArray1024.get32 rp j);
          offset <- j;
          offset <- (offset + len);
          coeff <- (BArray1024.get32 rp offset);
          t <@ HpolyTarget.M.__fqmul (zeta_0, coeff);
          coeff <- s;
          coeff <- (coeff - t);
          rp <- (BArray1024.set32 rp offset coeff);
          s <- (s + t);
          rp <- (BArray1024.set32 rp j s);
          j <- (j + 1);
        }
        start <- j;
        start <- (start + len);
      }
      len <- (len `|>>` 1);
    }
    return rp;
  }
  proc factored(rp:BArray1024.t) : BArray1024.t = {
    var counter, width:int;
    (rp, counter, width) <@ prefix(rp);
    rp <@ suffix(rp, counter, width);
    return rp;
  }
}.
