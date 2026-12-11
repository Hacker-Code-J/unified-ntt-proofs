(* Actual NTRU+768 source as 192 quartic remainder blocks. *)
require import AllCore IntDiv List.
from Jasmin require import JWord.
require import Array768 PolynomialBlock StridedRemainder.
require import NTRUMixedContracts NTRUMixedFullComposition NTRUMixedQuarticBridge.
require import NTRUMixedFullView NTRUMixedResiduePoints.
require import NTRUMixedRootPathsInitial NTRUMixedRootPathsTernary.
require NTRUMixedFullSource NTRUPlus768NTTStage1Algebra NTRUPlus768NTT.
require import NTRUMixedRootPaths64.
require import NTRUMixedRootPaths32.
require import NTRUMixedRootPaths16.
require import NTRUMixedRootPaths8.
require import NTRUMixedRootPaths4.

op remainder_coefficients (ap out:W16.t Array768.t) =
  forall k residue, 0<=k<192 => 0<=residue<4 =>
    observe out (4*k+residue) %% 3457 =
      component_eval (observe ap) 0 192 4 residue (leaf_point k) %% 3457.

op remainder_witnesses (ap out:W16.t Array768.t) =
  forall k, 0<=k<192 => exists corrections, forall x,
    eval (observe ap) 0 768 x =
      (x^4-leaf_point k)*strided_quotient (observe ap) 0 192 4 (leaf_point k) x+
      eval (observe out) (4*k) 4 x+3457*eval corrections 0 4 x.

lemma full_relation_remainders (ap out:W16.t Array768.t)
    (trace:W16.t Array768.t list) :
  full_relation ap trace out => remainder_coefficients ap out.
proof.
rewrite /full_relation /remainder_coefficients.
move=> [Hsize [Hinput [Houtput [S0 [S3 [S64 [S32 [S16 [S8 [S4 Hbound]]]]]]]]]]
  k residue Hk Hr.
have E0 := initial_component ap (nth witness trace 1) k residue S0 Hk Hr.
have E1 := ternary_component (nth witness trace 1) (nth witness trace 2) k residue S3 Hk Hr.
have C64 := stage64_contract (nth witness trace 2) (nth witness trace 3) S64.
have E2 := binary_component (nth witness trace 2) (nth witness trace 3)
  16 6 k residue (leaf_point k) binary_root_64
  _ _ Hk Hr C64 (binary_path_64 k Hk); first 2 done.
have C32 := stage32_contract (nth witness trace 3) (nth witness trace 4) S32.
have E3 := binary_component (nth witness trace 3) (nth witness trace 4)
  8 12 k residue (leaf_point k) binary_root_32
  _ _ Hk Hr C32 (binary_path_32 k Hk); first 2 done.
have C16 := stage16_contract (nth witness trace 4) (nth witness trace 5) S16.
have E4 := binary_component (nth witness trace 4) (nth witness trace 5)
  4 24 k residue (leaf_point k) binary_root_16
  _ _ Hk Hr C16 (binary_path_16 k Hk); first 2 done.
have C8 := stage8_contract (nth witness trace 5) (nth witness trace 6) S8.
have E5 := binary_component (nth witness trace 5) (nth witness trace 6)
  2 48 k residue (leaf_point k) binary_root_8
  _ _ Hk Hr C8 (binary_path_8 k Hk); first 2 done.
have C4 := stage4_contract (nth witness trace 6) out S4.
have E6 := binary_component (nth witness trace 6) out
  1 96 k residue (leaf_point k) binary_root_4
  _ _ Hk Hr C4 (binary_path_4 k Hk); first 2 done.
move: E0 E1 E2 E3 E4 E5 E6.
rewrite /= StridedRemainder.component_one.
move=> T0 T1 T2 T3 T4 T5 T6.
by rewrite T6 T5 T4 T3 T2 T1 T0.
qed.

lemma coefficients_give_witnesses (ap out:W16.t Array768.t) :
  remainder_coefficients ap out => remainder_witnesses ap out.
proof.
move=> Hcoeff k Hk.
apply (StridedRemainder.remainder_witness (observe ap) (observe out)
  0 (4*k) 192 4 (leaf_point k) 3457); first 2 done.
by move=> residue Hr; apply Hcoeff.
qed.

lemma full_relation_result (ap out:W16.t Array768.t) :
  (exists trace, full_relation ap trace out) =>
  remainder_coefficients ap out /\ remainder_witnesses ap out /\ centered out.
proof.
move=> [trace Htrace].
have Hcoeff := full_relation_remainders ap out trace Htrace.
split; first exact Hcoeff.
split; first exact (coefficients_give_witnesses ap out Hcoeff).
by move: Htrace; rewrite /full_relation; smt().
qed.

lemma actual_ntt_staged_total (rp0 ap0:W16.t Array768.t) :
  NTRUPlus768NTTStage1Algebra.input_qrange ap0 =>
  phoare [NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt :
    rp=rp0 /\ ap=ap0 ==> exists trace, full_relation ap0 trace res] = 1%r.
proof.
move=> Hi.
by conseq NTRUMixedFullSource.actual_ntt_full_equiv
  (full_result_total rp0 ap0 Hi) => /#.
qed.

lemma actual_ntt_quartic_functional (rp0 ap0:W16.t Array768.t) :
  NTRUPlus768NTTStage1Algebra.input_qrange ap0 =>
  hoare [NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt :
    rp=rp0 /\ ap=ap0 ==>
    remainder_coefficients ap0 res /\ remainder_witnesses ap0 res /\ centered res].
proof.
move=> Hi.
have Hpartial : hoare [NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt :
  rp=rp0 /\ ap=ap0 ==> exists trace, full_relation ap0 trace res].
+ by conseq (actual_ntt_staged_total rp0 ap0 Hi).
conseq Hpartial => //.
move=> &hr _ result Htrace.
exact (full_relation_result ap0 result Htrace).
qed.

lemma actual_ntt_lossless :
  islossless NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt.
proof.
by conseq NTRUMixedFullSource.actual_ntt_full_equiv full_result_lossless => /#.
qed.

lemma actual_ntt_quartic_total (rp0 ap0:W16.t Array768.t) :
  NTRUPlus768NTTStage1Algebra.input_qrange ap0 =>
  phoare [NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt :
    rp=rp0 /\ ap=ap0 ==>
    remainder_coefficients ap0 res /\ remainder_witnesses ap0 res /\ centered res] = 1%r.
proof.
move=> Hi.
by conseq actual_ntt_lossless (actual_ntt_quartic_functional rp0 ap0 Hi).
qed.
