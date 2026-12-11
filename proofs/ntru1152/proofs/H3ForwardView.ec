(* M22 H3: verification view of stage 1 of the extracted _poly_ntt (cut unchanged). *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target.

module H3Fwd = {
  proc stage1(rp:BArray2304.t) : BArray2304.t * W64.t * BArray576.t = {
    var zetasp:BArray576.t;
    var k:W64.t;
    var zeta_0:W16.t;
    var i:W64.t;
    var a1:W16.t;
    var t:W16.t;
    var a0:W16.t;
    var x:W16.t;
    zetasp <- witness;
    zetasp <- zETAS;
    k <- (W64.of_int 1);
    zeta_0 <- (BArray576.get16 zetasp (W64.to_uint k));
    k <- (k + (W64.of_int 1));
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int (1152 %/ 2)))) {
      a1 <-
      (BArray2304.get16 rp (W64.to_uint (i + (W64.of_int (1152 %/ 2)))));
      t <@ H3Target.M.__fqmul (zeta_0, a1);
      a0 <- (BArray2304.get16 rp (W64.to_uint i));
      x <- a0;
      x <- (x + a1);
      x <- (x - t);
      x <@ H3Target.M.__barrett_reduce (x);
      rp <-
      (BArray2304.set16 rp (W64.to_uint (i + (W64.of_int (1152 %/ 2)))) x);
      x <- a0;
      x <- (x + t);
      x <@ H3Target.M.__barrett_reduce (x);
      rp <- (BArray2304.set16 rp (W64.to_uint i) x);
      i <- (i + (W64.of_int 1));
    }
    return (rp, k, zetasp);
  }
}.
