(* Generated source-derived layer view; no native stage entry. *)
require import AllCore IntDiv.
from Jasmin require import JModel_x86.
require import BArray256 BArray512 MLKEMRefTarget.
module MLKEMLayerView = {
  proc block(rp:BArray512.t, start:int, len:int, zeta_0:W16.t)
      : BArray512.t * int = {
    var s,m,t:W16.t;
    var j,cmp,offset:int;
    j <- start;
    cmp <- start;
    cmp <- cmp+len;
    while ((j < cmp)) {

          s <- (BArray512.get16 rp j);
          m <- s;
          offset <- j;
          offset <- (offset + len);
          t <- (BArray512.get16 rp offset);
          t <@ MLKEMRefTarget.M.__fqmul (t, zeta_0);
          m <- (m - t);
          t <- (t + s);
          rp <- (BArray512.set16 rp offset m);
          rp <- (BArray512.set16 rp j t);
          j <- (j + 1);
        
    }
    return (rp,j);
  }
  proc layer(rp:BArray512.t, zetasctr:int, len:int)
      : BArray512.t * int * int = {
    var zetasp:BArray256.t;
    var zeta_0:W16.t;
    var start,j:int;
    zetasp <- MLKEMRefTarget.jzetas;

      start <- 0;
      while ((start < 256)) {
        zetasctr <- (zetasctr + 1);
        zeta_0 <- (BArray256.get16 zetasp zetasctr);
        (rp,j) <@ block(rp,start,len,zeta_0);

        start <- j;
        start <- (start + len);
      }
      len <- (len `|>>` 1);
    
    return (rp,zetasctr,len);
  }
}.
