(* M21 H2 adapter: the forward NTT of the H2 translation computes, for every
   leaf k < 288, the remainder of the input modulo X^3 - leaf k (stride-3
   components), by composing the seven layer relations. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2ForwardView PolynomialBlock StridedRemainder MixedInverse.
require import H2Arithmetic H2Common H2ForwardStage1 H2ForwardRadix3 H2ForwardRadix2 H2ForwardResidue.
require import H2LeafPoints H2LeafPaths H2ZdecBridge H2TableBridge H2ForwardChain.
require import H2FwdR3_144 H2FwdR3_48 H2FwdR2_24 H2FwdR2_12 H2FwdR2_6 H2FwdR2_3.
import Ring.IntID IntOrder.

op s1all (A R : BArray1728.t) = forall k, 0 <= k < 432 => s1ok (ztab 1) A R k.

op fwd7 (A B1 B2 B3 B4 B5 B6 R : BArray1728.t) =
  s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\
  lay2 B3 B4 24 18 18 /\ lay2 B4 B5 12 36 36 /\ lay2 B5 B6 6 72 72 /\ lay2 B6 R 3 144 144.

(* ---- every layer output is bounded (needed as the next layer's input) ---- *)
lemma s1_bnd (A R : BArray1728.t) : s1all A R => bnd R.
proof.
move=> H j Hj.
case (j < 432) => Hlt.
+ by have := H j _; [smt() | rewrite /s1ok; smt()].
by have := H (j - 432) _; [smt() | rewrite /s1ok /=; smt()].
qed.

lemma lay3_bnd (A R : BArray1728.t) (s k0 cnt : int) : 0 < s => 3 * s * cnt = 864 => lay3 A R s k0 cnt => bnd R.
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

lemma lay2_bnd (A R : BArray1728.t) (s k0 cnt : int) : 0 < s => 2 * s * cnt = 864 => lay2 A R s k0 cnt => bnd R.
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

(* ---- layer lemmas with the input bound moved into the precondition ---- *)
lemma r3h_144 (A : BArray1728.t) : hoare [H2Fwd.r3layer :
  rp = A /\ bnd A /\ step = W64.of_int 144 /\ k = W64.of_int 2 ==>
  res.`2 = W64.of_int 6 /\ res.`3 = ztable /\ lay3 A res.`1 144 2 2].
proof.
have [H|H] : bnd A \/ !bnd A by smt().
+ by conseq (r3layer_144_functional A H).
by proc; exfalso; smt().
qed.

lemma r3h_48 (A : BArray1728.t) : hoare [H2Fwd.r3layer :
  rp = A /\ bnd A /\ step = W64.of_int 48 /\ k = W64.of_int 6 ==>
  res.`2 = W64.of_int 18 /\ res.`3 = ztable /\ lay3 A res.`1 48 6 6].
proof.
have [H|H] : bnd A \/ !bnd A by smt().
+ by conseq (r3layer_48_functional A H).
by proc; exfalso; smt().
qed.

lemma r2h_24 (A : BArray1728.t) : hoare [H2Fwd.r2layer :
  rp = A /\ bnd A /\ step = W64.of_int 24 /\ k = W64.of_int 18 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 36 /\ lay2 A res.`1 24 18 18].
proof.
have [H|H] : bnd A \/ !bnd A by smt().
+ by conseq (r2layer_24_functional A H).
by proc; exfalso; smt().
qed.

lemma r2h_12 (A : BArray1728.t) : hoare [H2Fwd.r2layer :
  rp = A /\ bnd A /\ step = W64.of_int 12 /\ k = W64.of_int 36 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 72 /\ lay2 A res.`1 12 36 36].
proof.
have [H|H] : bnd A \/ !bnd A by smt().
+ by conseq (r2layer_12_functional A H).
by proc; exfalso; smt().
qed.

lemma r2h_6 (A : BArray1728.t) : hoare [H2Fwd.r2layer :
  rp = A /\ bnd A /\ step = W64.of_int 6 /\ k = W64.of_int 72 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 144 /\ lay2 A res.`1 6 72 72].
proof.
have [H|H] : bnd A \/ !bnd A by smt().
+ by conseq (r2layer_6_functional A H).
by proc; exfalso; smt().
qed.

lemma r2h_3 (A : BArray1728.t) : hoare [H2Fwd.r2layer :
  rp = A /\ bnd A /\ step = W64.of_int 3 /\ k = W64.of_int 144 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 288 /\ lay2 A res.`1 3 144 144].
proof.
have [H|H] : bnd A \/ !bnd A by smt().
+ by conseq (r2layer_3_functional A H).
by proc; exfalso; smt().
qed.


lemma full_layers (A : BArray1728.t) : in_q A =>
  hoare [H2Fwd.full : rp = A ==> exists B1 B2 B3 B4 B5 B6, fwd7 A B1 B2 B3 B4 B5 B6 res].
proof.
move=> Hin; proc.
seq 1 : (k = W64.of_int 2 /\ s1all A rp).
+ by call (stage1_functional A Hin); auto => /> /#.
exlim rp => B1.
seq 1 : (k = W64.of_int 6 /\ s1all A B1 /\ lay3 B1 rp 144 2 2).
+ call (r3h_144 B1); auto => /> &hr H1.
  by apply (s1_bnd A).
exlim rp => B2.
seq 1 : (k = W64.of_int 18 /\ zs = ztable /\ s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 rp 48 6 6).
+ call (r3h_48 B2); auto => /> &hr H1 H2.
  by apply (lay3_bnd B1 B2 144 2 2).
exlim rp => B3.
seq 1 : (k = W64.of_int 36 /\ zs = ztable /\ s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\
         lay2 B3 rp 24 18 18).
+ call (r2h_24 B3).
  auto => /> &hr H1 H2 H3.
  by apply (lay3_bnd B2 B3 48 6 6).
exlim rp => B4.
seq 1 : (k = W64.of_int 72 /\ zs = ztable /\ s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\
         lay2 B3 B4 24 18 18 /\ lay2 B4 rp 12 36 36).
+ call (r2h_12 B4).
  auto => /> &hr H1 H2 H3 H4.
  by apply (lay2_bnd B3 B4 24 18 18).
exlim rp => B5.
seq 1 : (k = W64.of_int 144 /\ zs = ztable /\ s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\
         lay2 B3 B4 24 18 18 /\ lay2 B4 B5 12 36 36 /\ lay2 B5 rp 6 72 72).
+ call (r2h_6 B5).
  auto => /> &hr H1 H2 H3 H4 H5.
  by apply (lay2_bnd B4 B5 12 36 36).
exlim rp => B6.
call (r2h_3 B6).
auto => /> H1 H2 H3 H4 H5 H6.
split; first by apply (lay2_bnd B5 B6 6 72 72).
move=> _ r _ HR.
by exists B1 B2 B3 B4 B5 B6.
qed.

lemma dd (k a b : int) : 0 < a => 0 < b => k %/ a %/ b = k %/ (a * b).
proof. by move=> Ha Hb; rewrite -divz_mulp. qed.

lemma forward_chain (A B1 B2 B3 B4 B5 B6 R : BArray1728.t) (k r : int) :
  fwd7 A B1 B2 B3 B4 B5 B6 R => 0 <= k < 288 => 0 <= r < 3 =>
  observe R (3 * k + r) %% 3457 = component_eval (observe A) 0 288 3 r (leaf k) %% 3457.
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
have E7 := r2_step B6 R 3 144 144 k (leaf k) lev3 _ _ _ _ _ _ L6 r2root3 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 3 %/ 3 = 1) 1:// expr1 /leaf.
have E6 := r2_step B5 B6 6 72 72 (k %/ 2) (leaf k) lev6 _ _ _ _ _ _ L5 r2root6 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 6 %/ 3 = 2) 1://.
have E5 := r2_step B4 B5 12 36 36 (k %/ 4) (leaf k) lev12 _ _ _ _ _ _ L4 r2root12 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 12 %/ 3 = 4) 1://.
have E4 := r2_step B3 B4 24 18 18 (k %/ 8) (leaf k) lev24 _ _ _ _ _ _ L3 r2root24 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 24 %/ 3 = 8) 1://.
have E3 := r3_step B2 B3 48 6 6 (k %/ 16) (leaf k) lev48 _ _ _ _ _ _ L2 r3root48 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 48 %/ 3 = 16) 1://.
have E2 := r3_step B1 B2 144 2 2 (k %/ 48) (leaf k) lev144 _ _ _ _ _ _ L1 r3root144 _ r Hr; 1..6: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 144 %/ 3 = 48) 1://.
have E1 := s1_comp A B1 (k %/ 144) (leaf k) r (lev432 (k %/ 144)) R144 Hr S1 _ P144.
+ have [Z0 Z1] := s1root.
  have D1 := ztab_dec 1 _; first done.
  case: R144 => ->; rewrite /= D1.
  - by rewrite Z0.
  exact Z1.
move: E7 E6 E5 E4 E3 E2 E1.
rewrite (_ : 3 %/ 3 = 1) 1:// (_ : 6 %/ 3 = 2) 1:// (_ : 12 %/ 3 = 4) 1:// (_ : 24 %/ 3 = 8) 1://
        (_ : 48 %/ 3 = 16) 1:// (_ : 144 %/ 3 = 48) 1:// /=.
rewrite !dd //=.
rewrite component_one => -> -> -> -> -> -> ->.
done.
qed.

(* ---- the translated source procedure ---- *)
op fwd_post (A R : BArray1728.t) =
  forall k r, 0 <= k < 288 => 0 <= r < 3 =>
    observe R (3 * k + r) %% 3457 = component_eval (observe A) 0 288 3 r (leaf k) %% 3457.

lemma view_forward (A : BArray1728.t) : in_q A =>
  hoare [H2Fwd.full : rp = A ==> fwd_post A res /\ bnd res].
proof.
move=> Hin.
conseq (full_layers A Hin) => // &hr _ r [B1 B2 B3 B4 B5 B6 H].
split; first by move=> k q Hk Hq; apply (forward_chain A B1 B2 B3 B4 B5 B6 r).
by have [_ [_ [_ [_ [_ [L5 L6]]]]]] := H; apply (lay2_bnd B6 r 3 144 144).
qed.

