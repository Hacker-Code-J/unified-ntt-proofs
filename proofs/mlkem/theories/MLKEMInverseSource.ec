(* M20 R2 adapter: the original extracted ML-KEM ref _poly_invntt (W64 twiddle
   counter, single nested-loop procedure) is equivalent to MLKEMInverseView.full. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray256 BArray512 R2Target MLKEMInverseView.
import Ring.IntID IntOrder.

module MLKEMInverseActual = {
  proc layer(rp:BArray512.t, zetasctr:W64.t, len:int) : BArray512.t * W64.t = {
    var zetasp:BArray256.t;
    var zeta_0,t,s,m:W16.t;
    var start,j,cmp,offset:int;
    zetasp <- R2Target.jzetas_inv;
    start <- 0;
    while (start < 256) {
      zeta_0 <- BArray256.get16 zetasp (W64.to_uint zetasctr);
      zetasctr <- zetasctr + W64.of_int 1;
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
      start <- j;
      start <- start + len;
    }
    return (rp, zetasctr);
  }

  proc full(rp:BArray512.t) : BArray512.t = {
    var zetasctr:W64.t;
    var len:int;
    zetasctr <- W64.of_int 0;
    len <- 2;
    while (len <= 128) {
      (rp, zetasctr) <@ layer(rp, zetasctr, len);
      len <- len `<<` 1;
    }
    rp <@ MLKEMInverseView.scale(rp);
    return rp;
  }
}.

lemma actual_to_procedural :
  equiv [R2Target.M._poly_invntt ~ MLKEMInverseActual.full : ={rp} ==> ={res}].
proof.
proc; inline {2} MLKEMInverseActual.layer MLKEMInverseView.scale.
wp.
while (j{1} = j0{2} /\ rp{1} = rp1{2} /\ zeta_0{1} = zeta_00{2}).
+ wp; call (_ : ={a, b} ==> ={res}); first by sim.
  by auto.
wp.
while (rp{1} = rp{2} /\ ={len, zetasctr} /\ zetasp{1} = R2Target.jzetas_inv).
+ wp.
  while (rp{1} = rp0{2} /\ zetasctr{1} = zetasctr0{2} /\ ={start} /\
         len{1} = len0{2} /\ zetasp{1} = zetasp{2}).
  - wp.
    while (rp{1} = rp0{2} /\ ={j, cmp, zeta_0} /\ len{1} = len0{2}).
    * wp; call (_ : ={a, b} ==> ={res}); first by sim.
      wp; call (_ : ={a} ==> ={res}); first by sim.
      by auto.
    by auto.
  by auto.
by auto.
qed.

lemma uint_small (x : int) : 0 <= x < 18446744073709551616 => W64.to_uint (W64.of_int x) = x.
proof. by move=> Hx; rewrite W64.of_uintK modz_small. qed.

lemma layer_equiv (width count initial : int) :
  0 < width => 2 * width * count = 256 => 0 <= initial /\ initial + count <= 128 =>
  equiv [MLKEMInverseActual.layer ~ MLKEMInverseView.layer :
    rp{1} = rp{2} /\ zetasctr{1} = W64.of_int initial /\ len{1} = width /\
    zetasctr{2} = initial /\ len{2} = width /\ blocks{2} = count ==>
    res{1}.`1 = res{2}.`1 /\ res{1}.`2 = W64.of_int res{2}.`2 /\ res{2}.`2 = initial + count].
proof.
move=> Hw Hn Hi.
proc.
inline {2} MLKEMInverseView.block.
wp.
while (rp{1} = rp{2} /\ start{1} = 2 * width * round{2} /\
       zetasctr{1} = W64.of_int zetasctr{2} /\ zetasctr{2} = initial + round{2} /\
       0 <= round{2} <= count /\ len{1} = width /\ len{2} = width /\
       blocks{2} = count /\ zetasp{1} = R2Target.jzetas_inv).
+ wp.
  while (rp{1} = rp0{2} /\ ={j, cmp} /\ zeta_0{1} = zeta_00{2} /\ len{1} = len0{2} /\
         len0{2} = width /\ 2 * width * round{2} <= j{2} <= cmp{2} /\
         cmp{2} = 2 * width * round{2} + width).
  - wp; call (_ : ={a, b} ==> ={res}); first by sim.
    wp; call (_ : ={a} ==> ={res}); first by sim.
    auto => />; smt().
  auto => /> &2 Hr0 Hr1 Hlt1 Hlt2.
  have E : W64.to_uint (W64.of_int (initial + round{2})) = initial + round{2}.
  + by apply uint_small; smt().
  rewrite E /=.
  split; first smt().
  move=> j H1 H2 Hlo Hhi.
  have Ej : j = 2 * width * round{2} + width by smt().
  have Hstep : (2 * width * (round{2} + 1) < 256) = (round{2} + 1 < count).
  + by rewrite -Hn IntOrder.ltr_pmul2l 1:/#.
  rewrite Ej; smt().
auto => />; smt().
qed.

lemma shift_values :
  (2 `<<` 1) = 4 /\ (4 `<<` 1) = 8 /\ (8 `<<` 1) = 16 /\ (16 `<<` 1) = 32 /\
  (32 `<<` 1) = 64 /\ (64 `<<` 1) = 128 /\ (128 `<<` 1) = 256.
proof. by rewrite /(`<<`) /=. qed.

lemma fqmul_any : hoare [R2Target.M.__fqmul : true ==> true].
proof. by proc; auto. qed.

lemma barrett_any : hoare [R2Target.M.__barrett_reduce : true ==> true].
proof. by proc; auto. qed.

lemma layer_any : hoare [MLKEMInverseActual.layer : true ==> true].
proof.
proc.
while true.
+ wp; while true.
  - by wp; call fqmul_any; wp; call barrett_any; auto.
  by auto.
by auto.
qed.

lemma procedural_to_view :
  equiv [MLKEMInverseActual.full ~ MLKEMInverseView.full : ={rp} ==> ={res}].
proof.
proc.
call (_ : ={rp} ==> ={res}); first by sim.
unroll {1} 3; rcondt {1} 3; first by auto.
unroll {1} 5; rcondt {1} 5; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
unroll {1} 7; rcondt {1} 7; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
unroll {1} 9; rcondt {1} 9; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
unroll {1} 11; rcondt {1} 11; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
unroll {1} 13; rcondt {1} 13; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
unroll {1} 15; rcondt {1} 15; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
rcondf {1} 17; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
wp; call (layer_equiv 128 1 126 _ _ _) => //.
wp; call (layer_equiv 64 2 124 _ _ _) => //.
wp; call (layer_equiv 32 4 120 _ _ _) => //.
wp; call (layer_equiv 16 8 112 _ _ _) => //.
wp; call (layer_equiv 8 16 96 _ _ _) => //.
wp; call (layer_equiv 4 32 64 _ _ _) => //.
wp; call (layer_equiv 2 64 0 _ _ _) => //.
auto => />; smt(shift_values).
qed.

lemma actual_inverse_equiv :
  equiv [R2Target.M._poly_invntt ~ MLKEMInverseView.full : ={rp} ==> ={res}].
proof.
transitivity MLKEMInverseActual.full (={rp} ==> ={res}) (={rp} ==> ={res}).
+ by move=> &1 &2 H; exists rp{1}; rewrite H.
+ done.
+ exact actual_to_procedural.
exact procedural_to_view.
qed.
