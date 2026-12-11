require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
require SourceRefinement_MLDSALeaves0_32.
require SourceRefinement_MLDSALeaves32_64.
require SourceRefinement_MLDSALeaves64_96.
require SourceRefinement_MLDSALeaves96_128.
require SourceRefinement_MLDSALeaves128_160.
require SourceRefinement_MLDSALeaves160_192.
require SourceRefinement_MLDSALeaves192_224.
require SourceRefinement_MLDSALeaves224_256.
import Ring.IntID.

lemma all_leaf_refinements (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 0<=k<256 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k<32) => H32.
+ apply (SourceRefinement_MLDSALeaves0_32.leaves_0_32_refinement ap out trace k Hrelation).
  by rewrite Hlower H32.
case (k<64) => H64.
+ apply (SourceRefinement_MLDSALeaves32_64.leaves_32_64_refinement ap out trace k Hrelation).
  have Hlo : 32<=k by rewrite lezNgt.
  by rewrite Hlo H64.
case (k<96) => H96.
+ apply (SourceRefinement_MLDSALeaves64_96.leaves_64_96_refinement ap out trace k Hrelation).
  have Hlo : 64<=k by rewrite lezNgt.
  by rewrite Hlo H96.
case (k<128) => H128.
+ apply (SourceRefinement_MLDSALeaves96_128.leaves_96_128_refinement ap out trace k Hrelation).
  have Hlo : 96<=k by rewrite lezNgt.
  by rewrite Hlo H128.
case (k<160) => H160.
+ apply (SourceRefinement_MLDSALeaves128_160.leaves_128_160_refinement ap out trace k Hrelation).
  have Hlo : 128<=k by rewrite lezNgt.
  by rewrite Hlo H160.
case (k<192) => H192.
+ apply (SourceRefinement_MLDSALeaves160_192.leaves_160_192_refinement ap out trace k Hrelation).
  have Hlo : 160<=k by rewrite lezNgt.
  by rewrite Hlo H192.
case (k<224) => H224.
+ apply (SourceRefinement_MLDSALeaves192_224.leaves_192_224_refinement ap out trace k Hrelation).
  have Hlo : 192<=k by rewrite lezNgt.
  by rewrite Hlo H224.
apply (SourceRefinement_MLDSALeaves224_256.leaves_224_256_refinement ap out trace k Hrelation).
have Hlo : 224<=k by rewrite lezNgt.
by rewrite Hlo Hupper.
qed.

op [opaque] reference_result (ap out:BArray1024.t) =
  forall k r, 0<=k<256 => 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417.

op [opaque] remainder_result (ap out:BArray1024.t) =
  forall k, 0<=k<256 => exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value k)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
        8380417*eval corrections 0 1 x.

lemma full_relation_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  reference_result ap out /\ remainder_result ap out /\ SourceRefinement_MLDSAAdapter.final_bound out.
proof.
move=> Hrelation; split.
+ rewrite /reference_result; move=> k r Hk Hr.
  have [H _] := all_leaf_refinements ap out trace k Hrelation Hk.
  exact (H r Hr).
split.
+ rewrite /remainder_result; move=> k Hk.
  have [_ H] := all_leaf_refinements ap out trace k Hrelation Hk.
  exact H.
exact (SourceRefinement_MLDSAAdapter.trace_bound ap out trace Hrelation).
qed.

op [opaque] source_reference_result (ap out:BArray1024.t) =
  (exists trace, SourceComposition_MLDSA.full_relation ap trace out) /\
  reference_result ap out /\ remainder_result ap out /\ SourceRefinement_MLDSAAdapter.final_bound out.

lemma staged_result_equiv (ap out:BArray1024.t) :
  (exists trace, SourceComposition_MLDSA.full_relation ap trace out) = source_reference_result ap out.
proof.
rewrite eqboolP iffE /source_reference_result; split.
+ move=> [trace H]; split; first by exists trace.
  exact (full_relation_refinement ap out trace H).
by move=> [H _].
qed.

lemma actual_source_reference_total (ap:BArray1024.t) :
  MLDSAFullInstances0.Layer0.input_bound ap =>
  phoare [MLDSARefTarget.M.mldsa_ref_ntt : polynomial=ap ==>
    source_reference_result ap res] = 1%r.
proof.
move=> Hinput.
conseq (SourceComposition_MLDSA.actual_source_staged_total ap Hinput).
by move=> &hr Harg result; rewrite -staged_result_equiv.
qed.

lemma actual_source_remainder_total (ap:BArray1024.t) :
  MLDSAFullInstances0.Layer0.input_bound ap =>
  phoare [MLDSARefTarget.M.mldsa_ref_ntt : polynomial=ap ==>
    remainder_result ap res /\ SourceRefinement_MLDSAAdapter.final_bound res] = 1%r.
proof.
move=> Hinput.
conseq (_ : _ ==> source_reference_result ap res : >=1%r).
+ move=> &hr Harg result; rewrite /source_reference_result.
  by move=> [_ [_ H]].
by conseq (actual_source_reference_total ap Hinput).
qed.
