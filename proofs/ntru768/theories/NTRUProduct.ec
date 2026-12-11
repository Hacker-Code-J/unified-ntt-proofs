(* M20 R3b: NTRU+768 ref NTT product over the exports r3_ntt, r3_basemul and
   r3_invntt:  a' <- ntt(a); b' <- ntt(b); c <- basemul(a', b'); r <- invntt(c).
   For a, b with coefficients in [-q,q), every output coefficient lies in
   [-q,q) and is congruent mod q = 3457 to the exact coefficient of
   a*b mod X^768 - X^384 + 1.
   Reused unchanged: M11 forward theorem (NTRUMixedQuarticCorrectness), M11
   basemul_spec / basemul_spec_algebra, M11 residue points; R3a inverse theorem.
   Core extension used: TrinomialResidue.product_residue (new file). *)
require import AllCore IntDiv List Ring StdOrder StdBigop.
from Jasmin require import JWord JModel_x86.
require import Array4 Array768 BArray8 BArray1536 R3Target PolynomialBlock StridedRemainder.
require import NTRUInverseRadix2Common NTRUInverseFull NTRUInversePolynomial NTRUForwardBridge.
require import NTRUBasemul NTRUBasemulZetas TrinomialResidue NTRUMixedResiduePoints NTRUProductIntegers.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require NTRUMixedRootPathsInitial NTRUMixedQuarticCorrectness NTRUMixedContracts NTRUPlus768NTTStage1Algebra NTRUPlus768NTT.
import Ring.IntID IntOrder Bigint.

op qrange (a : BArray1536.t) = forall j, 0 <= j < 768 => -3457 <= observe a j < 3457.

op forward_post (A out : BArray1536.t) =
  (forall k r, 0 <= k < 192 => 0 <= r < 4 =>
     observe out (4 * k + r) %% 3457 = component_eval (observe A) 0 192 4 r (leaf_point k) %% 3457) /\
  (forall j, 0 <= j < 768 => -1728 <= observe out j <= 1728).

lemma obs_rep (b : BArray1536.t) (j : int) : 0 <= j < 768 =>
  NTRUMixedContracts.observe (rep b) j = observe b j.
proof. by move=> Hj; rewrite /NTRUMixedContracts.observe /coeff rep_get // /observe. qed.

lemma obs_rep_fun (b : BArray1536.t) (r k : int) : 0 <= r < 4 =>
  component_eval (NTRUMixedContracts.observe (rep b)) 0 192 4 r k =
  component_eval (observe b) 0 192 4 r k.
proof.
move=> Hr; rewrite /component_eval /eval; apply BIA.eq_big_int => i Hi /=.
by rewrite obs_rep 1:/#.
qed.

lemma forward_hoare (A : BArray1536.t) : qrange A =>
  hoare [R3Target.M.r3_ntt : ap = A ==> forward_post A res].
proof.
move=> HA.
exists* rp; elim* => R0.
have HQ : NTRUPlus768NTTStage1Algebra.input_qrange (rep A).
+ move=> j Hj; rewrite /in_qrange /coeff /q rep_get //.
  by have := HA j Hj; rewrite /observe.
conseq ntt_equiv (NTRUMixedQuarticCorrectness.actual_ntt_quartic_functional (rep R0) (rep A) HQ) => //.
+ by move=> &1 [E1 E2]; exists (rep R0, rep A); rewrite E1 E2.
move=> &1 &2 <- [Hrem [_ Hc]].
split.
+ move=> k r Hk Hr.
  have := Hrem k r Hk Hr.
  by rewrite obs_rep 1:/# obs_rep_fun.
move=> j Hj; have := Hc j Hj.
by rewrite obs_rep.
qed.

lemma forward_lossless : islossless R3Target.M.r3_ntt.
proof.
conseq ntt_equiv NTRUMixedQuarticCorrectness.actual_ntt_lossless => //.
by move=> &1 _; exists (rep rp{1}, rep ap{1}).
qed.

lemma basemul4_lossless : islossless R3Target.M.bm____basemul4.
proof. by proc; inline *; auto. qed.

lemma basemul_lossless : islossless R3Target.M.r3_basemul.
proof.
proc; inline R3Target.M.bm__jade_ntruplus_ntruplus768_amd64_ref_poly_basemul.
wp; while true (96 - W64.to_uint i).
+ move=> z; wp; call basemul4_lossless; wp; call basemul4_lossless; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 96 by move: Hlt; rewrite ultE uint_small.
  by rewrite w64_inc1 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt(W64.to_uint_cmp).
qed.

lemma basemul_call (A B : BArray1536.t) :
  hoare [R3Target.M.r3_basemul : ap = A /\ bp = B ==> forall k, 0 <= k < 192 => bm_ok A B res k].
proof. by proc; call (poly_basemul_functional A B); auto. qed.

(* ---------------- residue glue ---------------- *)
lemma obs_blk (X : BArray1536.t) (k r : int) : 0 <= r < 4 =>
  coeff (blk X k).[r] = observe X (4 * k + r).
proof. by move=> Hr; rewrite /blk Array4.initiE //= /coeff /observe. qed.

lemma block_residue (A B FA FB C : BArray1536.t) (k : int) :
  0 <= k < 192 => forward_post A FA => forward_post B FB => bm_ok FA FB C k =>
  forall r, 0 <= r < 4 =>
    -3457 <= observe C (4 * k + r) < 3457 /\
    observe C (4 * k + r) %% 3457 =
      component_eval (tconv (observe A) (observe B)) 0 192 4 r (leaf_point k) %% 3457.
proof.
move=> Hk [RA BA] [RB BB] Hok r Hr.
have [Z1 Z2] := zeta_cert k Hk.
have QA : in_qrange4 (blk FA k).
+ rewrite /in_qrange4 /in_qrange !obs_blk // /q.
  have T0 := BA (4 * k + 0) _; first smt().
  have T1 := BA (4 * k + 1) _; first smt().
  have T2 := BA (4 * k + 2) _; first smt().
  have T3 := BA (4 * k + 3) _; first smt().
  smt().
have QB : in_qrange4 (blk FB k).
+ rewrite /in_qrange4 /in_qrange !obs_blk // /q.
  have T0 := BB (4 * k + 0) _; first smt().
  have T1 := BB (4 * k + 1) _; first smt().
  have T2 := BB (4 * k + 2) _; first smt().
  have T3 := BB (4 * k + 3) _; first smt().
  smt().
have := basemul_spec_algebra witness (blk FA k) (blk FB k) (zw k) (leaf_point k) QA QB Z1 Z2.
move=> /= [#] Q0 Q1 Q2 Q3 C0 C1 C2 C3.
move: Hok; rewrite /bm_ok => Hok.
have Hc : forall j, 0 <= j < 4 => observe C (4 * k + j) = coeff (basemul_spec witness (blk FA k) (blk FB k) (zw k)).[j].
+ by move=> j Hj; rewrite -Hok obs_blk.
have [K0 [K1 [K2 K3]]] := c0_congr
  (coeff (blk FA k).[0]) (coeff (blk FA k).[1]) (coeff (blk FA k).[2]) (coeff (blk FA k).[3])
  (coeff (blk FB k).[0]) (coeff (blk FB k).[1]) (coeff (blk FB k).[2]) (coeff (blk FB k).[3])
  (comp (observe A) 0 (leaf_point k)) (comp (observe A) 1 (leaf_point k))
  (comp (observe A) 2 (leaf_point k)) (comp (observe A) 3 (leaf_point k))
  (comp (observe B) 0 (leaf_point k)) (comp (observe B) 1 (leaf_point k))
  (comp (observe B) 2 (leaf_point k)) (comp (observe B) 3 (leaf_point k))
  (leaf_point k) 3457 _ _ _ _ _ _ _ _; 1..8: by rewrite obs_blk // /comp; apply RA || apply RB.
rewrite (product_residue (observe A) (observe B) (leaf_point k) 3457 r Hr (leaf_trinomial k Hk)).
rewrite /qprod big4 /=.
move: Q0 Q1 Q2 Q3 C0 C1 C2 C3; rewrite /in_qrange /q => Q0 Q1 Q2 Q3 C0 C1 C2 C3.
case (r = 0) => E0.
+ rewrite E0 Hc // /=; split; first exact Q0.
  by rewrite C0 K0 shape0.
case (r = 1) => E1.
+ rewrite E1 Hc // /=; split; first exact Q1.
  by rewrite C1 K1 shape1.
case (r = 2) => E2.
+ rewrite E2 Hc // /=; split; first exact Q2.
  by rewrite C2 K2 shape2.
have -> : r = 3 by smt().
rewrite Hc // /=; split; first exact Q3.
by rewrite C3 K3.
qed.

lemma basemul_residues (A B FA FB C : BArray1536.t) :
  forward_post A FA => forward_post B FB => (forall k, 0 <= k < 192 => bm_ok FA FB C k) =>
  input_bound C /\ input_residues C (tconv (observe A) (observe B)).
proof.
move=> HA HB HC.
split.
+ move=> i Hi.
  have Hk : 0 <= i %/ 4 < 192 by smt().
  have Hr : 0 <= i %% 4 < 4 by smt().
  have [H _] := block_residue A B FA FB C (i %/ 4) Hk HA HB (HC (i %/ 4) Hk) (i %% 4) Hr.
  by move: H; rewrite (_ : 4 * (i %/ 4) + i %% 4 = i) 1:/# /bounded.
move=> k r Hk Hr.
by have [_ H] := block_residue A B FA FB C k Hk HA HB (HC k Hk) r Hr.
qed.

lemma inverse_call (C : BArray1536.t) (coeff : int -> int) :
  hoare [R3Target.M.r3_invntt : ap = C /\ input_bound C /\ input_residues C coeff ==>
    coefficient_result coeff res].
proof.
case (input_bound C /\ input_residues C coeff) => [[Hi He]|H]; last by exfalso => /#.
by conseq (r3_invntt_polynomial_total C coeff Hi He) => /#.
qed.

lemma inverse_lossless : islossless R3Target.M.r3_invntt.
proof. exact actual_inverse_lossless. qed.

module NTRUProduct = {
  proc mul(a : BArray1536.t, b : BArray1536.t, r : BArray1536.t) : BArray1536.t = {
    var fa, fb, c : BArray1536.t;
    fa <@ R3Target.M.r3_ntt(r, a);
    fb <@ R3Target.M.r3_ntt(r, b);
    c <@ R3Target.M.r3_basemul(r, fa, fb);
    r <@ R3Target.M.r3_invntt(r, c);
    return r;
  }
}.

op product_post (A B out : BArray1536.t) =
  forall i, 0 <= i < 768 => -3457 <= observe out i < 3457 /\
    observe out i %% 3457 = tconv (observe A) (observe B) i %% 3457.

lemma product_hoare (A B : BArray1536.t) : qrange A => qrange B =>
  hoare [NTRUProduct.mul : a = A /\ b = B ==> product_post A B res].
proof.
move=> HA HB.
proc.
seq 1 : (b = B /\ forward_post A fa).
+ by call (forward_hoare A HA); auto.
seq 1 : (forward_post A fa /\ forward_post B fb).
+ by call (forward_hoare B HB); auto.
exists* fa, fb; elim* => FA FB.
seq 1 : (forward_post A FA /\ forward_post B FB /\ forall k, 0 <= k < 192 => bm_ok FA FB c k).
+ by call (basemul_call FA FB); auto.
exists* c; elim* => C.
call (inverse_call C (tconv (observe A) (observe B))).
auto => /> RA BA RB BB HC.
have FA1 : forward_post A FA by split.
have FB1 : forward_post B FB by split.
exact (basemul_residues A B FA FB C FA1 FB1 HC).
qed.

lemma product_lossless : islossless NTRUProduct.mul.
proof.
proc.
call inverse_lossless; call basemul_lossless; call forward_lossless; call forward_lossless.
by auto.
qed.

lemma product_total (A B : BArray1536.t) : qrange A => qrange B =>
  phoare [NTRUProduct.mul : a = A /\ b = B ==> product_post A B res] = 1%r.
proof.
move=> HA HB.
by conseq product_lossless (product_hoare A B HA HB) => /#.
qed.
