(* M21 H2: NTRU+864 NTT product core (variant independent) over the H2 translation:
     a' <- ntt(a); b' <- ntt(b); c <- basemul(a', b'); r <- invntt(c).
   For a, b with coefficients in [-q,q), every output coefficient lies in
   [-q,q) and is congruent mod q = 3457 to the exact coefficient of
   a*b mod X^864 - X^432 + 1.
   Core extension used: TrinomialResidue3.product_residue (new file, P2). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1728 H2Target PolynomialBlock StridedRemainder MixedInverse.
require import H2Arithmetic H2Common H2ForwardStage1 H2ForwardRadix3 H2ForwardFull H2Basemul H2InversePolynomial.
require import H2LeafPoints H2ZdecBridge H2TableBridge TrinomialResidue3 H2ProductIntegers.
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

lemma block_residue (A B FA FB C : BArray1728.t) (k r : int) :
  fwd_post A FA => fwd_post B FB => bmall FA FB C 288 => 0 <= k < 288 => 0 <= r < 3 =>
  observe C (3 * k + r) %% 3457 =
    component_eval (tconv (observe A) (observe B)) 0 288 3 r (leaf k) %% 3457.
proof.
move=> HA HB HC Hk Hr.
rewrite (product_residue (observe A) (observe B) (leaf k) 3457 r Hr (leaf_tri k Hk)).
have := HC k Hk; rewrite /bmok => [#] _ _ _ _ _ _ K0 K1 K2.
have A0 := HA k 0 Hk _; first done. have A1 := HA k 1 Hk _; first done. have A2 := HA k 2 Hk _; first done.
have B0 := HB k 0 Hk _; first done. have B1 := HB k 1 Hk _; first done. have B2 := HB k 2 Hk _; first done.
move: A0 A1 A2 B0 B1 B2; rewrite /= -!/(comp _ _ (leaf k)) => A0 A1 A2 B0 B1 B2.
have Z := zw_leaf k Hk.
have [C0 [C1 C2]] := congr3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3457 A0 A1 A2 B0 B1 B2 Z.
case (r = 0) => R0.
+ by rewrite R0 cprod0 /= (back _ _ _ K0) C0.
case (r = 1) => R1.
+ by rewrite R1 cprod1 (back _ _ _ K1) C1.
have -> : r = 2 by smt().
by rewrite cprod2 (back _ _ _ K2) C2.
qed.

lemma basemul_residues (A B FA FB C : BArray1728.t) :
  fwd_post A FA => fwd_post B FB => bmall FA FB C 288 =>
  in_q C /\ input_residues C (tconv (observe A) (observe B)).
proof.
move=> HA HB HC.
split.
+ move=> j Hj.
  have Hk : 0 <= j %/ 3 < 288 by smt(divz_ge0 ltz_divLR).
  have Ej : j = 3 * (j %/ 3) + j %% 3 by smt(divz_eq).
  have := HC (j %/ 3) Hk; rewrite /bmok => [#] L0 U0 L1 U1 L2 U2 _ _ _.
  have : j %% 3 = 0 \/ j %% 3 = 1 \/ j %% 3 = 2 by smt(modz_ge0 ltz_pmod).
  by case=> [E|[E|E]]; rewrite Ej E /=; smt().
by move=> k r Hk Hr; apply (block_residue A B FA FB C k r).
qed.

op product_post (A B out : BArray1728.t) =
  forall i, 0 <= i < 864 => -3457 <= observe out i < 3457 /\
    observe out i %% 3457 = tconv (observe A) (observe B) i %% 3457.

