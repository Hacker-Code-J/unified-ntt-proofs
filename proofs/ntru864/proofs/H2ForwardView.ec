(* M21 H2 adapter: verification view of the extracted H2 _poly_ntt. The two
   outer step loops are replaced by explicit layer calls; every layer body is
   the extracted text, cut unchanged from context/H2Target.ec. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target.

module H2Fwd = {
  proc stage1(rp:BArray1728.t) : BArray1728.t * W64.t * BArray576.t = {
    var zetasp:BArray576.t;
    var k:W64.t;
    var zeta_0:W16.t;
    var i:W64.t;
    var a1:W16.t;
    var t:W16.t;
    var a0:W16.t;
    var x:W16.t;
    var step:W64.t;
    var start:W64.t;
    var zeta0:W16.t;
    var zeta1:W16.t;
    var s_k:W64.t;
    var s_zeta0:W16.t;
    var s_zeta1:W16.t;
    var s_start:W64.t;
    var stop:W64.t;
    var j:W64.t;
    var t0:W16.t;
    var a2:W16.t;
    var t1:W16.t;
    var t2:W16.t;
    var three:W64.t;
    zetasp <- witness;
    zetasp <- zETAS;
    k <- (W64.of_int 1);
    zeta_0 <- (BArray576.get16 zetasp (W64.to_uint k));
    k <- (k + (W64.of_int 1));
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int (864 %/ 2)))) {
      a1 <-
      (BArray1728.get16 rp (W64.to_uint (i + (W64.of_int (864 %/ 2)))));
      t <@ H2Target.M.__fqmul (zeta_0, a1);
      a0 <- (BArray1728.get16 rp (W64.to_uint i));
      x <- a0;
      x <- (x + a1);
      x <- (x - t);
      x <@ H2Target.M.__barrett_reduce (x);
      rp <-
      (BArray1728.set16 rp (W64.to_uint (i + (W64.of_int (864 %/ 2)))) x);
      x <- a0;
      x <- (x + t);
      x <@ H2Target.M.__barrett_reduce (x);
      rp <- (BArray1728.set16 rp (W64.to_uint i) x);
      i <- (i + (W64.of_int 1));
    }
    return (rp, k, zetasp);
  }

  proc r3layer(rp:BArray1728.t, step:W64.t, k:W64.t, zetasp:BArray576.t) : BArray1728.t * W64.t * BArray576.t = {
    var zeta_0:W16.t;
    var i:W64.t;
    var a1:W16.t;
    var t:W16.t;
    var a0:W16.t;
    var x:W16.t;
    var start:W64.t;
    var zeta0:W16.t;
    var zeta1:W16.t;
    var s_k:W64.t;
    var s_zeta0:W16.t;
    var s_zeta1:W16.t;
    var s_start:W64.t;
    var stop:W64.t;
    var j:W64.t;
    var t0:W16.t;
    var a2:W16.t;
    var t1:W16.t;
    var t2:W16.t;
    var three:W64.t;
      start <- (W64.of_int 0);
      while ((start \ult (W64.of_int 864))) {
        zetasp <- zETAS;
        zeta0 <- (BArray576.get16 zetasp (W64.to_uint k));
        k <- (k + (W64.of_int 1));
        zeta1 <- (BArray576.get16 zetasp (W64.to_uint k));
        k <- (k + (W64.of_int 1));
        s_k <- k;
        s_zeta0 <- zeta0;
        s_zeta1 <- zeta1;
        s_start <- start;
        i <- start;
        stop <- start;
        stop <- (stop + step);
        while ((i \ult stop)) {
          j <- i;
          j <- (j + step);
          a1 <- (BArray1728.get16 rp (W64.to_uint j));
          zeta0 <- s_zeta0;
          t0 <@ H2Target.M.__fqmul (zeta0, a1);
          j <- i;
          j <- (j + step);
          j <- (j + step);
          a2 <- (BArray1728.get16 rp (W64.to_uint j));
          zeta1 <- s_zeta1;
          t1 <@ H2Target.M.__fqmul (zeta1, a2);
          x <- t0;
          x <- (x - t1);
          t2 <@ H2Target.M.__fqmul ((W16.of_int (- 886)), x);
          a0 <- (BArray1728.get16 rp (W64.to_uint i));
          x <- a0;
          x <- (x - t0);
          x <- (x - t2);
          x <@ H2Target.M.__barrett_reduce (x);
          j <- i;
          j <- (j + step);
          j <- (j + step);
          rp <- (BArray1728.set16 rp (W64.to_uint j) x);
          x <- a0;
          x <- (x - t1);
          x <- (x + t2);
          x <@ H2Target.M.__barrett_reduce (x);
          j <- i;
          j <- (j + step);
          rp <- (BArray1728.set16 rp (W64.to_uint j) x);
          x <- a0;
          x <- (x + t0);
          x <- (x + t1);
          x <@ H2Target.M.__barrett_reduce (x);
          rp <- (BArray1728.set16 rp (W64.to_uint i) x);
          i <- (i + (W64.of_int 1));
        }
        k <- s_k;
        start <- s_start;
        start <- (start + step);
        start <- (start + step);
        start <- (start + step);
      }
    return (rp, k, zetasp);
  }

  proc r2layer(rp:BArray1728.t, step:W64.t, k:W64.t, zetasp:BArray576.t) : BArray1728.t * W64.t = {
    var zeta_0:W16.t;
    var i:W64.t;
    var a1:W16.t;
    var t:W16.t;
    var a0:W16.t;
    var x:W16.t;
    var start:W64.t;
    var zeta0:W16.t;
    var zeta1:W16.t;
    var s_k:W64.t;
    var s_zeta0:W16.t;
    var s_zeta1:W16.t;
    var s_start:W64.t;
    var stop:W64.t;
    var j:W64.t;
    var t0:W16.t;
    var a2:W16.t;
    var t1:W16.t;
    var t2:W16.t;
    var three:W64.t;
      start <- (W64.of_int 0);
      while ((start \ult (W64.of_int 864))) {
        zeta_0 <- (BArray576.get16 zetasp (W64.to_uint k));
        k <- (k + (W64.of_int 1));
        i <- start;
        stop <- start;
        stop <- (stop + step);
        while ((i \ult stop)) {
          j <- i;
          j <- (j + step);
          a1 <- (BArray1728.get16 rp (W64.to_uint j));
          t <@ H2Target.M.__fqmul (zeta_0, a1);
          a0 <- (BArray1728.get16 rp (W64.to_uint i));
          x <- a0;
          x <- (x - t);
          x <@ H2Target.M.__barrett_reduce (x);
          j <- i;
          j <- (j + step);
          rp <- (BArray1728.set16 rp (W64.to_uint j) x);
          x <- a0;
          x <- (x + t);
          x <@ H2Target.M.__barrett_reduce (x);
          rp <- (BArray1728.set16 rp (W64.to_uint i) x);
          i <- (i + (W64.of_int 1));
        }
        start <- (start + step);
        start <- (start + step);
      }
    return (rp, k);
  }

  proc full(rp:BArray1728.t) : BArray1728.t = {
    var k:W64.t;
    var zs:BArray576.t;
    (rp, k, zs) <@ stage1(rp);
    (rp, k, zs) <@ r3layer(rp, W64.of_int 144, k, zs);
    (rp, k, zs) <@ r3layer(rp, W64.of_int 48, k, zs);
    (rp, k) <@ r2layer(rp, W64.of_int 24, k, zs);
    (rp, k) <@ r2layer(rp, W64.of_int 12, k, zs);
    (rp, k) <@ r2layer(rp, W64.of_int 6, k, zs);
    (rp, k) <@ r2layer(rp, W64.of_int 3, k, zs);
    return rp;
  }
}.
