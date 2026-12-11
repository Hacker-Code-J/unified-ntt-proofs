(* M20 R1 adapter: the original extracted HAETAE _poly_invntt is equivalent
   to HAETAEInverseView.full (eight explicit layers and the final scaling). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyProductTarget HAETAEInverseView.
import Ring.IntID IntOrder.

(* Verbatim copy of the actual middle loop, as a procedure. *)
module HAETAEInverseActual = {
  proc layer(rp:BArray1024.t, zetasctr:int, len:int) : BArray1024.t * int = {
    var zetasp:BArray1024.t;
    var zeta_0,t,coeff,s:W32.t;
    var start,j,cmp,offset:int;
    zetasp <- HpolyProductTarget.jzetas_inv;
    start <- 0;
    while (start < 256) {
      zeta_0 <- BArray1024.get32 zetasp zetasctr;
      zetasctr <- zetasctr + 1;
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
      start <- j;
      start <- start + len;
    }
    return (rp, zetasctr);
  }

  proc full(rp:BArray1024.t) : BArray1024.t = {
    var zetasctr,len:int;
    zetasctr <- 0;
    len <- 1;
    while (len < 256) {
      (rp, zetasctr) <@ layer(rp, zetasctr, len);
      len <- len `<<` 1;
    }
    rp <@ HAETAEInverseView.scale(rp);
    return rp;
  }
}.

lemma actual_to_procedural :
  equiv [HpolyProductTarget.M._poly_invntt ~ HAETAEInverseActual.full :
    ={rp} ==> ={res}].
proof.
proc; inline {2} HAETAEInverseActual.layer HAETAEInverseView.scale.
wp.
while (j{1} = j0{2} /\ rp{1} = rp1{2} /\ zeta_0{1} = zeta_00{2}).
+ wp; call (_ : ={a, b} ==> ={res}); first by sim.
  by auto.
wp.
while (rp{1} = rp{2} /\ ={len, zetasctr} /\ zetasp{1} = HpolyProductTarget.jzetas_inv).
+ wp.
  while (rp{1} = rp0{2} /\ zetasctr{1} = zetasctr0{2} /\ ={start} /\
         len{1} = len0{2} /\ zetasp{1} = zetasp{2}).
  - wp.
    while (rp{1} = rp0{2} /\ ={j, cmp, zeta_0} /\ len{1} = len0{2}).
    * wp; call (_ : ={a, b} ==> ={res}); first by sim.
      by auto.
    by auto.
  by auto.
by auto.
qed.

lemma block_geometry (width count i : int) :
  0 < width => 2 * width * count = 256 => 0 <= i < count =>
  0 <= 2 * width * i /\ 2 * width * i + 2 * width <= 256.
proof.
move=> Hw Hn Hi; split.
+ apply IntOrder.mulr_ge0; smt().
have H : 2 * width * (i + 1) <= 2 * width * count.
+ apply IntOrder.ler_wpmul2l; smt().
smt().
qed.

lemma layer_equiv (width count initial : int) :
  0 < width => 2 * width * count = 256 =>
  equiv [HAETAEInverseActual.layer ~ HAETAEInverseView.layer :
    rp{1} = rp{2} /\ zetasctr{1} = initial /\ len{1} = width /\
    zetasctr{2} = initial /\ len{2} = width /\ blocks{2} = count ==>
    ={res} /\ res{2}.`2 = initial + count].
proof.
move=> Hw Hn.
proc.
inline {2} HAETAEInverseView.block.
wp.
while (rp{1} = rp{2} /\ start{1} = 2 * width * round{2} /\
       zetasctr{1} = zetasctr{2} /\ zetasctr{2} = initial + round{2} /\
       0 <= round{2} <= count /\ len{1} = width /\ len{2} = width /\
       blocks{2} = count /\ zetasp{1} = HpolyProductTarget.jzetas_inv).
+ wp.
  while (rp{1} = rp0{2} /\ ={j, cmp} /\
         zeta_0{1} = zeta_00{2} /\ len{1} = len0{2} /\ len0{2} = width /\
         2 * width * round{2} <= j{2} <= cmp{2} /\
         cmp{2} = 2 * width * round{2} + width).
  - wp; call (_ : ={a, b} ==> ={res}); first by sim.
    auto => />; smt().
  auto => /> &2 Hr0 Hr1 Hlt1 Hlt2.
  split; first smt().
  move=> j H1 H2 Hlo Hhi.
  have Ej : j = 2 * width * round{2} + width by smt().
  rewrite Ej; smt().
auto => />.
smt().
qed.

lemma shift_values :
  (1 `<<` 1) = 2 /\ (2 `<<` 1) = 4 /\ (4 `<<` 1) = 8 /\ (8 `<<` 1) = 16 /\
  (16 `<<` 1) = 32 /\ (32 `<<` 1) = 64 /\ (64 `<<` 1) = 128 /\ (128 `<<` 1) = 256.
proof. by rewrite /(`<<`) /=. qed.

lemma fqmul_any : hoare [HpolyProductTarget.M.__fqmul : true ==> true].
proof. by proc; inline *; auto. qed.

lemma layer_any : hoare [HAETAEInverseActual.layer : true ==> true].
proof.
proc.
while true.
+ wp; while true.
  - by wp; call fqmul_any; auto.
  by auto.
by auto.
qed.

lemma procedural_to_view :
  equiv [HAETAEInverseActual.full ~ HAETAEInverseView.full :
    ={rp} ==> ={res}].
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
unroll {1} 17; rcondt {1} 17; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
rcondf {1} 19; first by move=> &m; do! (wp; call layer_any); auto => />; smt(shift_values).
wp; call (layer_equiv 128 1 254 _ _) => //.
wp; call (layer_equiv 64 2 252 _ _) => //.
wp; call (layer_equiv 32 4 248 _ _) => //.
wp; call (layer_equiv 16 8 240 _ _) => //.
wp; call (layer_equiv 8 16 224 _ _) => //.
wp; call (layer_equiv 4 32 192 _ _) => //.
wp; call (layer_equiv 2 64 128 _ _) => //.
wp; call (layer_equiv 1 128 0 _ _) => //.
auto => />; smt(shift_values).
qed.

lemma actual_inverse_equiv :
  equiv [HpolyProductTarget.M._poly_invntt ~ HAETAEInverseView.full :
    ={rp} ==> ={res}].
proof.
transitivity HAETAEInverseActual.full (={rp} ==> ={res}) (={rp} ==> ={res}).
+ by move=> &1 &2 H; exists rp{1}; rewrite H.
+ done.
+ exact actual_to_procedural.
exact procedural_to_view.
qed.
