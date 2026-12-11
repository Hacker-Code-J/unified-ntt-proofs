(* M22 H3: NTRU+1152 NTT product core (variant independent): basemul output blocks are
   the quartic residues of a*b mod X^1152 - X^576 + 1 at the leaf points.
   Core extension used: TrinomialResidue1152.product_residue (new file, P2). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray2304 H3Target PolynomialBlock StridedRemainder MixedInverse.
require import H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3ForwardFull H3Basemul H3InversePolynomial.
require import H2LeafPoints H3ZdecBridge H3TableBridge TrinomialResidue1152 H3ProductIntegers.
import Ring.IntID IntOrder.

lemma zw_leaf (k : int) : 0 <= k < 288 => decode (zw k) %% 3457 = leaf k %% 3457.
proof.
move=> Hk.
have Hb : 0 <= k %/ 2 < 144 by smt(divz_ge0 ltz_divLR).
have [R0 R1] := r2root3 (k %/ 2) Hb.
have Dz := ztab_dec (144 + k %/ 2) _; first smt().
have Hz := ztab_range (144 + k %/ 2) _; first smt().
case (k %% 2 = 0) => E.
+ have Ek : 2 * (k %/ 2) = k by smt(divz_eq).
  move: R0; rewrite Ek => R0.
  rewrite /zw E /= Dz /leaf.
  apply back; rewrite (_ : zdec (144 + k %/ 2) - lev3 k = - (lev3 k - zdec (144 + k %/ 2))) 1:#ring.
  by apply neg0.
have M1 : k %% 2 = 1 by clear R0 R1 Dz Hz; smt(modz_ge0 ltz_pmod).
have Ek : 2 * (k %/ 2) + 1 = k by have := divz_eq k 2; clear R0 R1 Dz Hz; smt().
move: R1; rewrite Ek => R1.
rewrite /zw E /= /leaf.
have Hn : (decode (- ztab (144 + k %/ 2)) + zdec (144 + k %/ 2)) %% 3457 = 0.
+ rewrite -Dz /decode negE //.
  by rewrite modzDm (_ : (- W16.to_sint (ztab (144 + k %/ 2))) * 2775 + W16.to_sint (ztab (144 + k %/ 2)) * 2775 = 0) 1:#ring.
apply back.
rewrite (_ : decode (- ztab (144 + k %/ 2)) - lev3 k =
             (decode (- ztab (144 + k %/ 2)) + zdec (144 + k %/ 2)) - (lev3 k + zdec (144 + k %/ 2))) 1:#ring.
by apply add0; [done | apply neg0].
qed.

lemma block_residue (A B FA FB C : BArray2304.t) (k r : int) :
  fwd_post A FA => fwd_post B FB => bmall FA FB C 288 => 0 <= k < 288 => 0 <= r < 4 =>
  observe C (4 * k + r) %% 3457 =
    component_eval (tconv (observe A) (observe B)) 0 288 4 r (leaf k) %% 3457.
proof.
move=> HA HB HC Hk Hr.
rewrite (product_residue (observe A) (observe B) (leaf k) 3457 r Hr (leaf_tri k Hk)).
have := HC k Hk; rewrite /bmok => [#] _ _ _ _ _ _ _ _ K0 K1 K2 K3.
have A0 := HA k 0 Hk _; first done. have A1 := HA k 1 Hk _; first done.
have A2 := HA k 2 Hk _; first done. have A3 := HA k 3 Hk _; first done.
have B0 := HB k 0 Hk _; first done. have B1 := HB k 1 Hk _; first done.
have B2 := HB k 2 Hk _; first done. have B3 := HB k 3 Hk _; first done.
move: A0 A1 A2 A3 B0 B1 B2 B3; rewrite /= -!/(comp _ _ (leaf k)) => A0 A1 A2 A3 B0 B1 B2 B3.
have Z := zw_leaf k Hk.
have [C0 [C1 [C2 C3]]] := congr4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3457 A0 A1 A2 A3 B0 B1 B2 B3 Z.
case (r = 0) => R0.
+ by rewrite R0 qprod0 /= (back _ _ _ K0) C0.
case (r = 1) => R1.
+ by rewrite R1 qprod1 (back _ _ _ K1) C1.
case (r = 2) => R2.
+ by rewrite R2 qprod2 (back _ _ _ K2) C2.
have -> : r = 3 by smt().
by rewrite qprod3 (back _ _ _ K3) C3.
qed.

lemma basemul_residues (A B FA FB C : BArray2304.t) :
  fwd_post A FA => fwd_post B FB => bmall FA FB C 288 =>
  in_q C /\ input_residues C (tconv (observe A) (observe B)).
proof.
move=> HA HB HC.
split.
+ move=> j Hj.
  have Hk : 0 <= j %/ 4 < 288 by smt(divz_ge0 ltz_divLR).
  have Ej : j = 4 * (j %/ 4) + j %% 4 by smt(divz_eq).
  have := HC (j %/ 4) Hk; rewrite /bmok => [#] L0 U0 L1 U1 L2 U2 L3 U3 _ _ _ _.
  have : j %% 4 = 0 \/ j %% 4 = 1 \/ j %% 4 = 2 \/ j %% 4 = 3 by smt(modz_ge0 ltz_pmod).
  by case=> [E|[E|[E|E]]]; rewrite Ej E /=; smt().
by move=> k r Hk Hr; apply (block_residue A B FA FB C k r).
qed.

op product_post (A B out : BArray2304.t) =
  forall i, 0 <= i < 1152 => -3457 <= observe out i < 3457 /\
    observe out i %% 3457 = tconv (observe A) (observe B) i %% 3457.
