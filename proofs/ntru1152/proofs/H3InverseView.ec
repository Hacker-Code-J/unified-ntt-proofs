(* M22 H3: verification view of the final stage of the extracted _poly_invntt (cut unchanged). *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target.

module H3Inv = {
  proc ifinal(rp:BArray2304.t) : BArray2304.t = {
    var i:W64.t;
    var a0:W16.t;
    var a1:W16.t;
    var x:W16.t;
    var t0:W16.t;
    var t1:W16.t;
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int (1152 %/ 2)))) {
      a0 <- (BArray2304.get16 rp (W64.to_uint i));
      a1 <-
      (BArray2304.get16 rp (W64.to_uint (i + (W64.of_int (1152 %/ 2)))));
      x <- a0;
      x <- (x + a1);
      t0 <@ H3Target.M.__barrett_reduce (x);
      x <- a0;
      x <- (x - a1);
      t1 <@ H3Target.M.__fqmul ((W16.of_int (- 1665)), x);
      x <- t0;
      x <- (x - t1);
      x <@ H3Target.M.__fqmul ((W16.of_int (- 1693)), x);
      rp <- (BArray2304.set16 rp (W64.to_uint i) x);
      x <@ H3Target.M.__fqmul ((W16.of_int 71), t1);
      rp <-
      (BArray2304.set16 rp (W64.to_uint (i + (W64.of_int (1152 %/ 2)))) x);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
}.
