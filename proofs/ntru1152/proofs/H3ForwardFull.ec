(* M22 H3: forward composition of the NTRU+1152 layer relations (stride-4 components at the
   288 leaf points). Stride port of the layer-independent part of M21 H2ForwardFull. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target PolynomialBlock StridedRemainder MixedInverse.
require import H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3ForwardRadix2 H3ForwardResidue.
require import H2LeafPoints H2LeafPaths H3ZdecBridge H3TableBridge H3ForwardChain.
import Ring.IntID IntOrder.

op s1all (A R : BArray2304.t) = forall k, 0 <= k < 576 => s1ok (ztab 1) A R k.

op fwd7 (A B1 B2 B3 B4 B5 B6 R : BArray2304.t) =
  s1all A B1 /\ lay3 B1 B2 192 2 2 /\ lay3 B2 B3 64 6 6 /\
  lay2 B3 B4 32 18 18 /\ lay2 B4 B5 16 36 36 /\ lay2 B5 B6 8 72 72 /\ lay2 B6 R 4 144 144.



lemma s1_bnd (A R : BArray2304.t) : s1all A R => bnd R.
proof.
move=> H j Hj.
case (j < 576) => Hlt.
+ by have := H j _; [smt() | rewrite /s1ok; smt()].
by have := H (j - 576) _; [smt() | rewrite /s1ok /=; smt()].
qed.

lemma lay3_bnd (A R : BArray2304.t) (s k0 cnt : int) : 0 < s => 3 * s * cnt = 1152 => lay3 A R s k0 cnt => bnd R.
proof.
move=> Hs Hn H j Hj.
have H3 : 0 < 3 * s by smt().
have Ej : j = j %/ (3 * s) * (3 * s) + j %% (3 * s) by apply divz_eq.
have Hb : 0 <= j %/ (3 * s) < cnt.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hu : 0 <= j %% (3 * s) < 3 * s by smt(modz_ge0 ltz_pmod).
have Eu : j %% (3 * s) = j %% (3 * s) %/ s * s + j %% (3 * s) %% s by apply divz_eq.
have Ht : 0 <= j %% (3 * s) %/ s < 3.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hi : 0 <= j %% (3 * s) %% s < s by smt(modz_ge0 ltz_pmod).
have := H (j %/ (3 * s)) (j %% (3 * s) %% s) Hb Hi; rewrite /r3ok => [#] L0 U0 L1 U1 L2 U2 _.
case (j %% (3 * s) %/ s = 0) => T0.
+ by rewrite Ej Eu T0 /= (_ : j %/ (3 * s) * (3 * s) = 3 * s * (j %/ (3 * s))) 1:#ring; smt().
case (j %% (3 * s) %/ s = 1) => T1.
+ by rewrite Ej Eu T1 /= (_ : j %/ (3 * s) * (3 * s) + (s + j %% (3 * s) %% s) =
     3 * s * (j %/ (3 * s)) + j %% (3 * s) %% s + s) 1:#ring; smt().
have T2 : j %% (3 * s) %/ s = 2 by smt().
by rewrite Ej Eu T2 /= (_ : j %/ (3 * s) * (3 * s) + (2 * s + j %% (3 * s) %% s) =
     3 * s * (j %/ (3 * s)) + j %% (3 * s) %% s + 2 * s) 1:#ring; smt().
qed.

lemma lay2_bnd (A R : BArray2304.t) (s k0 cnt : int) : 0 < s => 2 * s * cnt = 1152 => lay2 A R s k0 cnt => bnd R.
proof.
move=> Hs Hn H j Hj.
have H2 : 0 < 2 * s by smt().
have Ej : j = j %/ (2 * s) * (2 * s) + j %% (2 * s) by apply divz_eq.
have Hb : 0 <= j %/ (2 * s) < cnt.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hu : 0 <= j %% (2 * s) < 2 * s by smt(modz_ge0 ltz_pmod).
case (j %% (2 * s) < s) => Hlt.
+ have := H (j %/ (2 * s)) (j %% (2 * s)) Hb _; first smt().
  rewrite /r2ok => [#] L0 U0 _.
  by rewrite Ej (_ : j %/ (2 * s) * (2 * s) = 2 * s * (j %/ (2 * s))) 1:#ring; smt().
have := H (j %/ (2 * s)) (j %% (2 * s) - s) Hb _; first smt().
rewrite /r2ok => [#] _ _ L1 U1 _.
by rewrite Ej (_ : j %/ (2 * s) * (2 * s) + j %% (2 * s) = 2 * s * (j %/ (2 * s)) + (j %% (2 * s) - s) + s) 1:#ring; smt().
qed.

lemma dd (k a b : int) : 0 < a => 0 < b => k %/ a %/ b = k %/ (a * b).
proof. by move=> Ha Hb; rewrite -divz_mulp. qed.

lemma forward_chain (A B1 B2 B3 B4 B5 B6 R : BArray2304.t) (k r : int) :
  fwd7 A B1 B2 B3 B4 B5 B6 R => 0 <= k < 288 => 0 <= r < 4 =>
  observe R (4 * k + r) %% 3457 = component_eval (observe A) 0 288 4 r (leaf k) %% 3457.
proof.
move=> Hf Hk Hr.
have R2 : 0 <= k %/ 2 < 144 by smt(divz_ge0 ltz_divLR).
have R4 : 0 <= k %/ 4 < 72 by smt(divz_ge0 ltz_divLR).
have R8 : 0 <= k %/ 8 < 36 by smt(divz_ge0 ltz_divLR).
have R16 : 0 <= k %/ 16 < 18 by smt(divz_ge0 ltz_divLR).
have R48 : 0 <= k %/ 48 < 6 by smt(divz_ge0 ltz_divLR).
have R144 : k %/ 144 = 0 \/ k %/ 144 = 1 by smt(divz_ge0 ltz_divLR).
have [S1 [L1 [L2 [L3 [L4 [L5 L6]]]]]] := Hf.
have [P2 [P4 [P8 [P16 [P48 P144]]]]] := paths k Hk.
have E7 := r2_step B6 R 4 144 144 k (leaf k) lev3 _ _ _ _ _ _ L6 r2root3 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 4 %/ 4 = 1) 1:// expr1 /leaf.
have E6 := r2_step B5 B6 8 72 72 (k %/ 2) (leaf k) lev6 _ _ _ _ _ _ L5 r2root6 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 8 %/ 4 = 2) 1://.
have E5 := r2_step B4 B5 16 36 36 (k %/ 4) (leaf k) lev12 _ _ _ _ _ _ L4 r2root12 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 16 %/ 4 = 4) 1://.
have E4 := r2_step B3 B4 32 18 18 (k %/ 8) (leaf k) lev24 _ _ _ _ _ _ L3 r2root24 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 32 %/ 4 = 8) 1://.
have E3 := r3_step B2 B3 64 6 6 (k %/ 16) (leaf k) lev48 _ _ _ _ _ _ L2 r3root48 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 64 %/ 4 = 16) 1://.
have E2 := r3_step B1 B2 192 2 2 (k %/ 48) (leaf k) lev144 _ _ _ _ _ _ L1 r3root144 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 192 %/ 4 = 48) 1://.
have E1 := s1_comp A B1 (k %/ 144) (leaf k) r (lev432 (k %/ 144)) R144 Hr S1 _ P144.
+ have [Z0 Z1] := s1root.
  have D1 := ztab_dec 1 _; first done.
  case: R144 => ->; rewrite /= D1.
  - by rewrite Z0.
  exact Z1.
move: E7 E6 E5 E4 E3 E2 E1.
rewrite (_ : 4 %/ 4 = 1) 1:// (_ : 8 %/ 4 = 2) 1:// (_ : 16 %/ 4 = 4) 1:// (_ : 32 %/ 4 = 8) 1://
        (_ : 64 %/ 4 = 16) 1:// (_ : 192 %/ 4 = 48) 1:// /=.
rewrite !dd //=.
rewrite component_one => -> -> -> -> -> -> ->.
done.
qed.

op fwd_post (A R : BArray2304.t) =
  forall k r, 0 <= k < 288 => 0 <= r < 4 =>
    observe R (4 * k + r) %% 3457 = component_eval (observe A) 0 288 4 r (leaf k) %% 3457.

