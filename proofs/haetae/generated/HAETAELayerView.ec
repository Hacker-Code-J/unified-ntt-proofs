(* Generated source-derived verification view, not a native entry. *)
require import AllCore IntDiv.
from Jasmin require import JModel_x86.
require import BArray1024 HpolyTarget HAETAEStageView.
module HAETAELayerView = {
  proc block(rp:BArray1024.t, start:int, len:int, zeta_0:W32.t)
      : BArray1024.t * int = {
    var s, coeff, t:W32.t;
    var j, cmp, offset:int;
    j <- start;
    cmp <- start;
    cmp <- cmp + len;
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
    return (rp,j);
  }
  proc layer(rp:BArray1024.t, zetasctr:int, len:int)
      : BArray1024.t * int * int = {
    var zetasp:BArray1024.t;
    var zeta_0:W32.t;
    var start,j:int;
    zetasp <- HpolyTarget.jzetas;

      start <- 0;
      while ((start < 256)) {
        zetasctr <- (zetasctr + 1);
        zeta_0 <- (BArray1024.get32 zetasp zetasctr);
        (rp, j) <@ block(rp, start, len, zeta_0);

        start <- j;
        start <- (start + len);
      }
      len <- (len `|>>` 1);
    
    return (rp,zetasctr,len);
  }
  proc prefix2(rp:BArray1024.t) : BArray1024.t * BArray1024.t * int * int = {
    var mid:BArray1024.t;
    var counter,width:int;
    (rp,counter,width) <@ layer(rp,0,128);
    mid <- rp;
    (rp,counter,width) <@ layer(rp,counter,width);
    return (mid,rp,counter,width);
  }
  proc factored2(rp:BArray1024.t) : BArray1024.t = {
    var mid:BArray1024.t;
    var counter,width:int;
    (mid,rp,counter,width) <@ prefix2(rp);
    rp <@ HAETAEStageView.suffix(rp,counter,width);
    return rp;
  }
}.
