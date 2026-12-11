require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_224 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe out) 224].

lemma path_shape_224 : SplitTree_MLDSAData.path 224 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,6195333)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_224 /=. qed.

lemma states_first_224 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_224 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_224 /first_state /slice /=. qed.

lemma states_last_224 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_224 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 224.
proof. by rewrite /states_224 /final_state /=. qed.

lemma leaf_224_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 224) (states_224 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 0 2917338
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_28_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 224 2917338 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 56 0 348812
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_56 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_56_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 224 224 348812 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 112 0 6195333
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_112 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_112_0.
have Efinal : edge_contract 8380417 2 1 224 224 6195333
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 224 224 6195333
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 224 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_224 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 224 224 6195333 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 224).
have T7 := trace_cons_intro 8380417 1 (2,1,6195333) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224) (slice (SourceRefinement_MLDSAAdapter.observe out) 224) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,348812) [(2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224) [slice (SourceRefinement_MLDSAAdapter.observe out) 224] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2917338) [(2,2,348812); (2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 224] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,2917338); (2,2,348812); (2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 224] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 224] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 224] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 224] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,6195333)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 224] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_224 /states_224 /=.
qed.

(* CONTROL: LEAF_COORDINATE_224 *)
lemma leaf_224_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (224+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 224 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 224)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 224) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 224) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 224 SourceRefinement_MLDSAAdapter.leaf_index_224.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_224_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_224 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_224 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 224) 256 (SplitTree_MLDSAData.path 224)
    (states_224 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 224) 256
  (SplitTree_MLDSAData.path 224) (states_224 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_225 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe out) 225].

lemma path_shape_225 : SplitTree_MLDSAData.path 225 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,2185084)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_225 /=. qed.

lemma states_first_225 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_225 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_225 /first_state /slice /=. qed.

lemma states_last_225 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_225 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 225.
proof. by rewrite /states_225 /final_state /=. qed.

lemma leaf_225_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 225) (states_225 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 0 2917338
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_28_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 224 2917338 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 56 0 348812
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_56 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_56_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 224 224 348812 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 112 1 2185084
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_112 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_112_1.
have Efinal : edge_contract 8380417 2 1 224 225 2185084
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 224 225 2185084
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 225 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_225 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 224 225 2185084 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 225).
have T7 := trace_cons_intro 8380417 1 (2,1,2185084) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224) (slice (SourceRefinement_MLDSAAdapter.observe out) 225) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,348812) [(2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224) [slice (SourceRefinement_MLDSAAdapter.observe out) 225] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2917338) [(2,2,348812); (2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 225] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,2917338); (2,2,348812); (2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 225] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 225] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 225] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 225] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,348812); (2,1,2185084)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 224; slice (SourceRefinement_MLDSAAdapter.observe out) 225] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_225 /states_225 /=.
qed.

(* CONTROL: LEAF_COORDINATE_225 *)
lemma leaf_225_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (225+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 225 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 225)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 225) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 225) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 225 SourceRefinement_MLDSAAdapter.leaf_index_225.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_225_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_225 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_225 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 225) 256 (SplitTree_MLDSAData.path 225)
    (states_225 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 225) 256
  (SplitTree_MLDSAData.path 225) (states_225 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_226 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226;
   slice (SourceRefinement_MLDSAAdapter.observe out) 226].

lemma path_shape_226 : SplitTree_MLDSAData.path 226 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,3123762)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_226 /=. qed.

lemma states_first_226 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_226 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_226 /first_state /slice /=. qed.

lemma states_last_226 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_226 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 226.
proof. by rewrite /states_226 /final_state /=. qed.

lemma leaf_226_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 226) (states_226 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 0 2917338
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_28_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 224 2917338 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 56 1 8031605
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_56 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_56_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 224 226 8031605 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 113 0 3123762
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_113 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_113_0.
have Efinal : edge_contract 8380417 2 1 226 226 3123762
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 226 226 3123762
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 226 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_226 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 226 226 3123762 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 226).
have T7 := trace_cons_intro 8380417 1 (2,1,3123762) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226) (slice (SourceRefinement_MLDSAAdapter.observe out) 226) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8031605) [(2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226) [slice (SourceRefinement_MLDSAAdapter.observe out) 226] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2917338) [(2,2,8031605); (2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 226] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,2917338); (2,2,8031605); (2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 226] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 226] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 226] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 226] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,3123762)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 226] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_226 /states_226 /=.
qed.

(* CONTROL: LEAF_COORDINATE_226 *)
lemma leaf_226_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (226+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 226 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 226)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 226) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 226) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 226 SourceRefinement_MLDSAAdapter.leaf_index_226.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_226_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_226 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_226 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 226) 256 (SplitTree_MLDSAData.path 226)
    (states_226 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 226) 256
  (SplitTree_MLDSAData.path 226) (states_226 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_227 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226;
   slice (SourceRefinement_MLDSAAdapter.observe out) 227].

lemma path_shape_227 : SplitTree_MLDSAData.path 227 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,5256655)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_227 /=. qed.

lemma states_first_227 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_227 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_227 /first_state /slice /=. qed.

lemma states_last_227 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_227 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 227.
proof. by rewrite /states_227 /final_state /=. qed.

lemma leaf_227_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 227) (states_227 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 0 2917338
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_28_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 224 2917338 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 56 1 8031605
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_56 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_56_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 224 226 8031605 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 113 1 5256655
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_113 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_113_1.
have Efinal : edge_contract 8380417 2 1 226 227 5256655
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 226 227 5256655
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 227 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_227 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 226 227 5256655 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 227).
have T7 := trace_cons_intro 8380417 1 (2,1,5256655) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226) (slice (SourceRefinement_MLDSAAdapter.observe out) 227) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8031605) [(2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226) [slice (SourceRefinement_MLDSAAdapter.observe out) 227] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2917338) [(2,2,8031605); (2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 227] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,2917338); (2,2,8031605); (2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 227] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 227] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 227] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 227] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,2917338); (2,2,8031605); (2,1,5256655)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 226; slice (SourceRefinement_MLDSAAdapter.observe out) 227] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_227 /states_227 /=.
qed.

(* CONTROL: LEAF_COORDINATE_227 *)
lemma leaf_227_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (227+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 227 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 227)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 227) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 227) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 227 SourceRefinement_MLDSAAdapter.leaf_index_227.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_227_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_227 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_227 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 227) 256 (SplitTree_MLDSAData.path 227)
    (states_227 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 227) 256
  (SplitTree_MLDSAData.path 227) (states_227 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_228 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228;
   slice (SourceRefinement_MLDSAAdapter.observe out) 228].

lemma path_shape_228 : SplitTree_MLDSAData.path 228 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,2358373)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_228 /=. qed.

lemma states_first_228 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_228 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_228 /first_state /slice /=. qed.

lemma states_last_228 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_228 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 228.
proof. by rewrite /states_228 /final_state /=. qed.

lemma leaf_228_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 228) (states_228 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 1 5463079
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_28_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 228 5463079 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 57 0 8052569
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_57 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_57_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 228 228 8052569 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 114 0 2358373
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_114 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_114_0.
have Efinal : edge_contract 8380417 2 1 228 228 2358373
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 228 228 2358373
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 228 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_228 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 228 228 2358373 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 228).
have T7 := trace_cons_intro 8380417 1 (2,1,2358373) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228) (slice (SourceRefinement_MLDSAAdapter.observe out) 228) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8052569) [(2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228) [slice (SourceRefinement_MLDSAAdapter.observe out) 228] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5463079) [(2,2,8052569); (2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 228] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,5463079); (2,2,8052569); (2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 228] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 228] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 228] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 228] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,2358373)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 228] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_228 /states_228 /=.
qed.

(* CONTROL: LEAF_COORDINATE_228 *)
lemma leaf_228_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (228+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 228 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 228)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 228) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 228) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 228 SourceRefinement_MLDSAAdapter.leaf_index_228.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_228_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_228 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_228 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 228) 256 (SplitTree_MLDSAData.path 228)
    (states_228 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 228) 256
  (SplitTree_MLDSAData.path 228) (states_228 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_229 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228;
   slice (SourceRefinement_MLDSAAdapter.observe out) 229].

lemma path_shape_229 : SplitTree_MLDSAData.path 229 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,6022044)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_229 /=. qed.

lemma states_first_229 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_229 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_229 /first_state /slice /=. qed.

lemma states_last_229 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_229 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 229.
proof. by rewrite /states_229 /final_state /=. qed.

lemma leaf_229_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 229) (states_229 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 1 5463079
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_28_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 228 5463079 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 57 0 8052569
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_57 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_57_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 228 228 8052569 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 114 1 6022044
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_114 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_114_1.
have Efinal : edge_contract 8380417 2 1 228 229 6022044
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 228 229 6022044
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 229 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_229 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 228 229 6022044 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 229).
have T7 := trace_cons_intro 8380417 1 (2,1,6022044) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228) (slice (SourceRefinement_MLDSAAdapter.observe out) 229) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8052569) [(2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228) [slice (SourceRefinement_MLDSAAdapter.observe out) 229] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5463079) [(2,2,8052569); (2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 229] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,5463079); (2,2,8052569); (2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 229] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 229] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 229] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 229] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,8052569); (2,1,6022044)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 228; slice (SourceRefinement_MLDSAAdapter.observe out) 229] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_229 /states_229 /=.
qed.

(* CONTROL: LEAF_COORDINATE_229 *)
lemma leaf_229_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (229+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 229 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 229)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 229) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 229) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 229 SourceRefinement_MLDSAAdapter.leaf_index_229.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_229_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_229 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_229 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 229) 256 (SplitTree_MLDSAData.path 229)
    (states_229 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 229) 256
  (SplitTree_MLDSAData.path 229) (states_229 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_230 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230;
   slice (SourceRefinement_MLDSAAdapter.observe out) 230].

lemma path_shape_230 : SplitTree_MLDSAData.path 230 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,6187330)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_230 /=. qed.

lemma states_first_230 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_230 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_230 /first_state /slice /=. qed.

lemma states_last_230 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_230 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 230.
proof. by rewrite /states_230 /final_state /=. qed.

lemma leaf_230_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 230) (states_230 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 1 5463079
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_28_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 228 5463079 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 57 1 327848
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_57 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_57_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 228 230 327848 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 115 0 6187330
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_115 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_115_0.
have Efinal : edge_contract 8380417 2 1 230 230 6187330
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 230 230 6187330
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 230 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_230 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 230 230 6187330 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 230).
have T7 := trace_cons_intro 8380417 1 (2,1,6187330) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230) (slice (SourceRefinement_MLDSAAdapter.observe out) 230) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,327848) [(2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230) [slice (SourceRefinement_MLDSAAdapter.observe out) 230] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5463079) [(2,2,327848); (2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 230] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,5463079); (2,2,327848); (2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 230] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 230] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 230] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 230] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,6187330)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 230] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_230 /states_230 /=.
qed.

(* CONTROL: LEAF_COORDINATE_230 *)
lemma leaf_230_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (230+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 230 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 230)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 230) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 230) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 230 SourceRefinement_MLDSAAdapter.leaf_index_230.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_230_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_230 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_230 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 230) 256 (SplitTree_MLDSAData.path 230)
    (states_230 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 230) 256
  (SplitTree_MLDSAData.path 230) (states_230 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_231 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230;
   slice (SourceRefinement_MLDSAAdapter.observe out) 231].

lemma path_shape_231 : SplitTree_MLDSAData.path 231 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,2193087)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_231 /=. qed.

lemma states_first_231 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_231 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_231 /first_state /slice /=. qed.

lemma states_last_231 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_231 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 231.
proof. by rewrite /states_231 /final_state /=. qed.

lemma leaf_231_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 231) (states_231 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 0 2815639
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_14_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 224 2815639 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 28 1 5463079
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_28_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 224 228 5463079 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 57 1 327848
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_57 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_57_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 228 230 327848 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 115 1 2193087
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_115 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_115_1.
have Efinal : edge_contract 8380417 2 1 230 231 2193087
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 230 231 2193087
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 231 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_231 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 230 231 2193087 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 231).
have T7 := trace_cons_intro 8380417 1 (2,1,2193087) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230) (slice (SourceRefinement_MLDSAAdapter.observe out) 231) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,327848) [(2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230) [slice (SourceRefinement_MLDSAAdapter.observe out) 231] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5463079) [(2,2,327848); (2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 231] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2815639) [(2,4,5463079); (2,2,327848); (2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 231] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 231] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 231] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 231] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,2815639); (2,4,5463079); (2,2,327848); (2,1,2193087)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 228; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 230; slice (SourceRefinement_MLDSAAdapter.observe out) 231] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_231 /states_231 /=.
qed.

(* CONTROL: LEAF_COORDINATE_231 *)
lemma leaf_231_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (231+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 231 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 231)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 231) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 231) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 231 SourceRefinement_MLDSAAdapter.leaf_index_231.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_231_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_231 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_231 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 231) 256 (SplitTree_MLDSAData.path 231)
    (states_231 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 231) 256
  (SplitTree_MLDSAData.path 231) (states_231 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_232 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe out) 232].

lemma path_shape_232 : SplitTree_MLDSAData.path 232 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,5365997)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_232 /=. qed.

lemma states_first_232 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_232 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_232 /first_state /slice /=. qed.

lemma states_last_232 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_232 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 232.
proof. by rewrite /states_232 /final_state /=. qed.

lemma leaf_232_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 232) (states_232 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 0 1853806
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_29_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 232 1853806 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 58 0 1011223
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_58 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_58_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 232 232 1011223 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 116 0 5365997
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_116 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_116_0.
have Efinal : edge_contract 8380417 2 1 232 232 5365997
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 232 232 5365997
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 232 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_232 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 232 232 5365997 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 232).
have T7 := trace_cons_intro 8380417 1 (2,1,5365997) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232) (slice (SourceRefinement_MLDSAAdapter.observe out) 232) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1011223) [(2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232) [slice (SourceRefinement_MLDSAAdapter.observe out) 232] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1853806) [(2,2,1011223); (2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 232] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,1853806); (2,2,1011223); (2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 232] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 232] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 232] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 232] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,5365997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 232] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_232 /states_232 /=.
qed.

(* CONTROL: LEAF_COORDINATE_232 *)
lemma leaf_232_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (232+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 232 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 232)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 232) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 232) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 232 SourceRefinement_MLDSAAdapter.leaf_index_232.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_232_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_232 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_232 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 232) 256 (SplitTree_MLDSAData.path 232)
    (states_232 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 232) 256
  (SplitTree_MLDSAData.path 232) (states_232 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_233 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe out) 233].

lemma path_shape_233 : SplitTree_MLDSAData.path 233 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,3014420)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_233 /=. qed.

lemma states_first_233 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_233 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_233 /first_state /slice /=. qed.

lemma states_last_233 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_233 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 233.
proof. by rewrite /states_233 /final_state /=. qed.

lemma leaf_233_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 233) (states_233 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 0 1853806
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_29_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 232 1853806 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 58 0 1011223
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_58 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_58_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 232 232 1011223 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 116 1 3014420
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_116 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_116_1.
have Efinal : edge_contract 8380417 2 1 232 233 3014420
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 232 233 3014420
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 233 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_233 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 232 233 3014420 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 233).
have T7 := trace_cons_intro 8380417 1 (2,1,3014420) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232) (slice (SourceRefinement_MLDSAAdapter.observe out) 233) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1011223) [(2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232) [slice (SourceRefinement_MLDSAAdapter.observe out) 233] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1853806) [(2,2,1011223); (2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 233] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,1853806); (2,2,1011223); (2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 233] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 233] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 233] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 233] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,1011223); (2,1,3014420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 232; slice (SourceRefinement_MLDSAAdapter.observe out) 233] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_233 /states_233 /=.
qed.

(* CONTROL: LEAF_COORDINATE_233 *)
lemma leaf_233_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (233+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 233 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 233)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 233) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 233) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 233 SourceRefinement_MLDSAAdapter.leaf_index_233.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_233_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_233 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_233 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 233) 256 (SplitTree_MLDSAData.path 233)
    (states_233 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 233) 256
  (SplitTree_MLDSAData.path 233) (states_233 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_234 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234;
   slice (SourceRefinement_MLDSAAdapter.observe out) 234].

lemma path_shape_234 : SplitTree_MLDSAData.path 234 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,6663603)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_234 /=. qed.

lemma states_first_234 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_234 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_234 /first_state /slice /=. qed.

lemma states_last_234 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_234 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 234.
proof. by rewrite /states_234 /final_state /=. qed.

lemma leaf_234_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 234) (states_234 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 0 1853806
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_29_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 232 1853806 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 58 1 7369194
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_58 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_58_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 232 234 7369194 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 117 0 6663603
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_117 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_117_0.
have Efinal : edge_contract 8380417 2 1 234 234 6663603
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 234 234 6663603
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 234 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_234 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 234 234 6663603 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 234).
have T7 := trace_cons_intro 8380417 1 (2,1,6663603) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234) (slice (SourceRefinement_MLDSAAdapter.observe out) 234) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7369194) [(2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234) [slice (SourceRefinement_MLDSAAdapter.observe out) 234] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1853806) [(2,2,7369194); (2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 234] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,1853806); (2,2,7369194); (2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 234] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 234] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 234] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 234] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,6663603)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 234] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_234 /states_234 /=.
qed.

(* CONTROL: LEAF_COORDINATE_234 *)
lemma leaf_234_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (234+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 234 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 234)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 234) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 234) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 234 SourceRefinement_MLDSAAdapter.leaf_index_234.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_234_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_234 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_234 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 234) 256 (SplitTree_MLDSAData.path 234)
    (states_234 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 234) 256
  (SplitTree_MLDSAData.path 234) (states_234 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_235 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234;
   slice (SourceRefinement_MLDSAAdapter.observe out) 235].

lemma path_shape_235 : SplitTree_MLDSAData.path 235 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,1716814)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_235 /=. qed.

lemma states_first_235 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_235 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_235 /first_state /slice /=. qed.

lemma states_last_235 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_235 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 235.
proof. by rewrite /states_235 /final_state /=. qed.

lemma leaf_235_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 235) (states_235 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 0 1853806
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_29_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 232 1853806 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 58 1 7369194
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_58 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_58_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 232 234 7369194 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 117 1 1716814
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_117 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_117_1.
have Efinal : edge_contract 8380417 2 1 234 235 1716814
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 234 235 1716814
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 235 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_235 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 234 235 1716814 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 235).
have T7 := trace_cons_intro 8380417 1 (2,1,1716814) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234) (slice (SourceRefinement_MLDSAAdapter.observe out) 235) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7369194) [(2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234) [slice (SourceRefinement_MLDSAAdapter.observe out) 235] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1853806) [(2,2,7369194); (2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 235] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,1853806); (2,2,7369194); (2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 235] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 235] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 235] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 235] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,1853806); (2,2,7369194); (2,1,1716814)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 234; slice (SourceRefinement_MLDSAAdapter.observe out) 235] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_235 /states_235 /=.
qed.

(* CONTROL: LEAF_COORDINATE_235 *)
lemma leaf_235_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (235+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 235 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 235)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 235) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 235) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 235 SourceRefinement_MLDSAAdapter.leaf_index_235.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_235_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_235 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_235 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 235) 256 (SplitTree_MLDSAData.path 235)
    (states_235 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 235) 256
  (SplitTree_MLDSAData.path 235) (states_235 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_236 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236;
   slice (SourceRefinement_MLDSAAdapter.observe out) 236].

lemma path_shape_236 : SplitTree_MLDSAData.path 236 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,2926054)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_236 /=. qed.

lemma states_first_236 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_236 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_236 /first_state /slice /=. qed.

lemma states_last_236 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_236 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 236.
proof. by rewrite /states_236 /final_state /=. qed.

lemma leaf_236_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 236) (states_236 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 1 6526611
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_29_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 236 6526611 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 59 0 6026202
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_59 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_59_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 236 236 6026202 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 118 0 2926054
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_118 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_118_0.
have Efinal : edge_contract 8380417 2 1 236 236 2926054
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 236 236 2926054
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 236 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_236 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 236 236 2926054 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 236).
have T7 := trace_cons_intro 8380417 1 (2,1,2926054) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236) (slice (SourceRefinement_MLDSAAdapter.observe out) 236) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6026202) [(2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236) [slice (SourceRefinement_MLDSAAdapter.observe out) 236] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6526611) [(2,2,6026202); (2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 236] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,6526611); (2,2,6026202); (2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 236] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 236] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 236] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 236] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,2926054)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 236] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_236 /states_236 /=.
qed.

(* CONTROL: LEAF_COORDINATE_236 *)
lemma leaf_236_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (236+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 236 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 236)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 236) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 236) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 236 SourceRefinement_MLDSAAdapter.leaf_index_236.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_236_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_236 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_236 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 236) 256 (SplitTree_MLDSAData.path 236)
    (states_236 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 236) 256
  (SplitTree_MLDSAData.path 236) (states_236 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_237 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236;
   slice (SourceRefinement_MLDSAAdapter.observe out) 237].

lemma path_shape_237 : SplitTree_MLDSAData.path 237 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,5454363)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_237 /=. qed.

lemma states_first_237 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_237 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_237 /first_state /slice /=. qed.

lemma states_last_237 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_237 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 237.
proof. by rewrite /states_237 /final_state /=. qed.

lemma leaf_237_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 237) (states_237 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 1 6526611
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_29_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 236 6526611 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 59 0 6026202
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_59 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_59_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 236 236 6026202 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 118 1 5454363
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_118 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_118_1.
have Efinal : edge_contract 8380417 2 1 236 237 5454363
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 236 237 5454363
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 237 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_237 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 236 237 5454363 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 237).
have T7 := trace_cons_intro 8380417 1 (2,1,5454363) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236) (slice (SourceRefinement_MLDSAAdapter.observe out) 237) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6026202) [(2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236) [slice (SourceRefinement_MLDSAAdapter.observe out) 237] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6526611) [(2,2,6026202); (2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 237] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,6526611); (2,2,6026202); (2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 237] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 237] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 237] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 237] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,6026202); (2,1,5454363)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 236; slice (SourceRefinement_MLDSAAdapter.observe out) 237] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_237 /states_237 /=.
qed.

(* CONTROL: LEAF_COORDINATE_237 *)
lemma leaf_237_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (237+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 237 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 237)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 237) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 237) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 237 SourceRefinement_MLDSAAdapter.leaf_index_237.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_237_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_237 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_237 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 237) 256 (SplitTree_MLDSAData.path 237)
    (states_237 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 237) 256
  (SplitTree_MLDSAData.path 237) (states_237 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_238 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238;
   slice (SourceRefinement_MLDSAAdapter.observe out) 238].

lemma path_shape_238 : SplitTree_MLDSAData.path 238 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,7987710)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_238 /=. qed.

lemma states_first_238 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_238 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_238 /first_state /slice /=. qed.

lemma states_last_238 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_238 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 238.
proof. by rewrite /states_238 /final_state /=. qed.

lemma leaf_238_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 238) (states_238 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 1 6526611
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_29_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 236 6526611 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 59 1 2354215
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_59 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_59_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 236 238 2354215 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 119 0 7987710
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_119 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_119_0.
have Efinal : edge_contract 8380417 2 1 238 238 7987710
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 238 238 7987710
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 238 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_238 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 238 238 7987710 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 238).
have T7 := trace_cons_intro 8380417 1 (2,1,7987710) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238) (slice (SourceRefinement_MLDSAAdapter.observe out) 238) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2354215) [(2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238) [slice (SourceRefinement_MLDSAAdapter.observe out) 238] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6526611) [(2,2,2354215); (2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 238] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,6526611); (2,2,2354215); (2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 238] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 238] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 238] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 238] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,7987710)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 238] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_238 /states_238 /=.
qed.

(* CONTROL: LEAF_COORDINATE_238 *)
lemma leaf_238_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (238+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 238 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 238)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 238) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 238) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 238 SourceRefinement_MLDSAAdapter.leaf_index_238.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_238_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_238 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_238 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 238) 256 (SplitTree_MLDSAData.path 238)
    (states_238 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 238) 256
  (SplitTree_MLDSAData.path 238) (states_238 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_239 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238;
   slice (SourceRefinement_MLDSAAdapter.observe out) 239].

lemma path_shape_239 : SplitTree_MLDSAData.path 239 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,392707)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_239 /=. qed.

lemma states_first_239 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_239 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_239 /first_state /slice /=. qed.

lemma states_last_239 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_239 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 239.
proof. by rewrite /states_239 /final_state /=. qed.

lemma leaf_239_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 239) (states_239 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 0 7159240
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_7_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 224 7159240 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 14 1 5564778
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_14_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 224 232 5564778 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 29 1 6526611
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_29_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 232 236 6526611 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 59 1 2354215
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_59 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_59_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 236 238 2354215 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 119 1 392707
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_119 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_119_1.
have Efinal : edge_contract 8380417 2 1 238 239 392707
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 238 239 392707
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 239 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_239 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 238 239 392707 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 239).
have T7 := trace_cons_intro 8380417 1 (2,1,392707) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238) (slice (SourceRefinement_MLDSAAdapter.observe out) 239) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2354215) [(2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238) [slice (SourceRefinement_MLDSAAdapter.observe out) 239] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6526611) [(2,2,2354215); (2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 239] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5564778) [(2,4,6526611); (2,2,2354215); (2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 239] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7159240) [(2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 239] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 239] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 239] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,7159240); (2,8,5564778); (2,4,6526611); (2,2,2354215); (2,1,392707)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 232; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 236; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 238; slice (SourceRefinement_MLDSAAdapter.observe out) 239] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_239 /states_239 /=.
qed.

(* CONTROL: LEAF_COORDINATE_239 *)
lemma leaf_239_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (239+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 239 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 239)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 239) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 239) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 239 SourceRefinement_MLDSAAdapter.leaf_index_239.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_239_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_239 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_239 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 239) 256 (SplitTree_MLDSAData.path 239)
    (states_239 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 239) 256
  (SplitTree_MLDSAData.path 239) (states_239 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_240 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe out) 240].

lemma path_shape_240 : SplitTree_MLDSAData.path 240 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,8077412)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_240 /=. qed.

lemma states_first_240 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_240 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_240 /first_state /slice /=. qed.

lemma states_last_240 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_240 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 240.
proof. by rewrite /states_240 /final_state /=. qed.

lemma leaf_240_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 240) (states_240 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 0 3345963
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_30_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 240 3345963 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 60 0 4561790
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_60 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_60_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 240 240 4561790 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 120 0 8077412
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_120 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_120_0.
have Efinal : edge_contract 8380417 2 1 240 240 8077412
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 240 240 8077412
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 240 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_240 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 240 240 8077412 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 240).
have T7 := trace_cons_intro 8380417 1 (2,1,8077412) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240) (slice (SourceRefinement_MLDSAAdapter.observe out) 240) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4561790) [(2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240) [slice (SourceRefinement_MLDSAAdapter.observe out) 240] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3345963) [(2,2,4561790); (2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 240] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,3345963); (2,2,4561790); (2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 240] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 240] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 240] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 240] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,8077412)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 240] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_240 /states_240 /=.
qed.

(* CONTROL: LEAF_COORDINATE_240 *)
lemma leaf_240_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (240+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 240 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 240)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 240) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 240) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 240 SourceRefinement_MLDSAAdapter.leaf_index_240.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_240_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_240 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_240 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 240) 256 (SplitTree_MLDSAData.path 240)
    (states_240 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 240) 256
  (SplitTree_MLDSAData.path 240) (states_240 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_241 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe out) 241].

lemma path_shape_241 : SplitTree_MLDSAData.path 241 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,303005)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_241 /=. qed.

lemma states_first_241 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_241 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_241 /first_state /slice /=. qed.

lemma states_last_241 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_241 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 241.
proof. by rewrite /states_241 /final_state /=. qed.

lemma leaf_241_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 241) (states_241 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 0 3345963
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_30_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 240 3345963 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 60 0 4561790
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_60 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_60_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 240 240 4561790 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 120 1 303005
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_120 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_120_1.
have Efinal : edge_contract 8380417 2 1 240 241 303005
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 240 241 303005
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 241 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_241 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 240 241 303005 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 241).
have T7 := trace_cons_intro 8380417 1 (2,1,303005) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240) (slice (SourceRefinement_MLDSAAdapter.observe out) 241) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4561790) [(2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240) [slice (SourceRefinement_MLDSAAdapter.observe out) 241] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3345963) [(2,2,4561790); (2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 241] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,3345963); (2,2,4561790); (2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 241] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 241] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 241] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 241] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,4561790); (2,1,303005)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 240; slice (SourceRefinement_MLDSAAdapter.observe out) 241] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_241 /states_241 /=.
qed.

(* CONTROL: LEAF_COORDINATE_241 *)
lemma leaf_241_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (241+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 241 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 241)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 241) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 241) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 241 SourceRefinement_MLDSAAdapter.leaf_index_241.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_241_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_241 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_241 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 241) 256 (SplitTree_MLDSAData.path 241)
    (states_241 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 241) 256
  (SplitTree_MLDSAData.path 241) (states_241 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_242 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242;
   slice (SourceRefinement_MLDSAAdapter.observe out) 242].

lemma path_shape_242 : SplitTree_MLDSAData.path 242 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,3531229)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_242 /=. qed.

lemma states_first_242 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_242 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_242 /first_state /slice /=. qed.

lemma states_last_242 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_242 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 242.
proof. by rewrite /states_242 /final_state /=. qed.

lemma leaf_242_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 242) (states_242 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 0 3345963
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_30_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 240 3345963 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 60 1 3818627
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_60 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_60_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 240 242 3818627 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 121 0 3531229
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_121 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_121_0.
have Efinal : edge_contract 8380417 2 1 242 242 3531229
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 242 242 3531229
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 242 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_242 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 242 242 3531229 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 242).
have T7 := trace_cons_intro 8380417 1 (2,1,3531229) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242) (slice (SourceRefinement_MLDSAAdapter.observe out) 242) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3818627) [(2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242) [slice (SourceRefinement_MLDSAAdapter.observe out) 242] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3345963) [(2,2,3818627); (2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 242] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,3345963); (2,2,3818627); (2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 242] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 242] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 242] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 242] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,3531229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 242] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_242 /states_242 /=.
qed.

(* CONTROL: LEAF_COORDINATE_242 *)
lemma leaf_242_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (242+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 242 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 242)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 242) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 242) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 242 SourceRefinement_MLDSAAdapter.leaf_index_242.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_242_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_242 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_242 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 242) 256 (SplitTree_MLDSAData.path 242)
    (states_242 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 242) 256
  (SplitTree_MLDSAData.path 242) (states_242 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_243 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242;
   slice (SourceRefinement_MLDSAAdapter.observe out) 243].

lemma path_shape_243 : SplitTree_MLDSAData.path 243 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,4849188)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_243 /=. qed.

lemma states_first_243 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_243 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_243 /first_state /slice /=. qed.

lemma states_last_243 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_243 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 243.
proof. by rewrite /states_243 /final_state /=. qed.

lemma leaf_243_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 243) (states_243 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 0 3345963
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_30_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 240 3345963 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 60 1 3818627
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_60 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_60_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 240 242 3818627 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 121 1 4849188
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_121 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_121_1.
have Efinal : edge_contract 8380417 2 1 242 243 4849188
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 242 243 4849188
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 243 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_243 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 242 243 4849188 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 243).
have T7 := trace_cons_intro 8380417 1 (2,1,4849188) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242) (slice (SourceRefinement_MLDSAAdapter.observe out) 243) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3818627) [(2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242) [slice (SourceRefinement_MLDSAAdapter.observe out) 243] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3345963) [(2,2,3818627); (2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 243] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,3345963); (2,2,3818627); (2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 243] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 243] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 243] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 243] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,3345963); (2,2,3818627); (2,1,4849188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 242; slice (SourceRefinement_MLDSAAdapter.observe out) 243] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_243 /states_243 /=.
qed.

(* CONTROL: LEAF_COORDINATE_243 *)
lemma leaf_243_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (243+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 243 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 243)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 243) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 243) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 243 SourceRefinement_MLDSAAdapter.leaf_index_243.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_243_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_243 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_243 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 243) 256 (SplitTree_MLDSAData.path 243)
    (states_243 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 243) 256
  (SplitTree_MLDSAData.path 243) (states_243 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_244 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244;
   slice (SourceRefinement_MLDSAAdapter.observe out) 244].

lemma path_shape_244 : SplitTree_MLDSAData.path 244 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,4405932)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_244 /=. qed.

lemma states_first_244 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_244 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_244 /first_state /slice /=. qed.

lemma states_last_244 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_244 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 244.
proof. by rewrite /states_244 /final_state /=. qed.

lemma leaf_244_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 244) (states_244 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 1 5034454
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_30_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 244 5034454 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 61 0 6458164
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_61 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_61_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 244 244 6458164 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 122 0 4405932
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_122 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_122_0.
have Efinal : edge_contract 8380417 2 1 244 244 4405932
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 244 244 4405932
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 244 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_244 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 244 244 4405932 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 244).
have T7 := trace_cons_intro 8380417 1 (2,1,4405932) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244) (slice (SourceRefinement_MLDSAAdapter.observe out) 244) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6458164) [(2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244) [slice (SourceRefinement_MLDSAAdapter.observe out) 244] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5034454) [(2,2,6458164); (2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 244] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,5034454); (2,2,6458164); (2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 244] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 244] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 244] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 244] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,4405932)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 244] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_244 /states_244 /=.
qed.

(* CONTROL: LEAF_COORDINATE_244 *)
lemma leaf_244_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (244+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 244 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 244)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 244) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 244) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 244 SourceRefinement_MLDSAAdapter.leaf_index_244.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_244_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_244 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_244 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 244) 256 (SplitTree_MLDSAData.path 244)
    (states_244 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 244) 256
  (SplitTree_MLDSAData.path 244) (states_244 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_245 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244;
   slice (SourceRefinement_MLDSAAdapter.observe out) 245].

lemma path_shape_245 : SplitTree_MLDSAData.path 245 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,3974485)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_245 /=. qed.

lemma states_first_245 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_245 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_245 /first_state /slice /=. qed.

lemma states_last_245 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_245 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 245.
proof. by rewrite /states_245 /final_state /=. qed.

lemma leaf_245_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 245) (states_245 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 1 5034454
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_30_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 244 5034454 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 61 0 6458164
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_61 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_61_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 244 244 6458164 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 122 1 3974485
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_122 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_122_1.
have Efinal : edge_contract 8380417 2 1 244 245 3974485
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 244 245 3974485
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 245 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_245 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 244 245 3974485 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 245).
have T7 := trace_cons_intro 8380417 1 (2,1,3974485) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244) (slice (SourceRefinement_MLDSAAdapter.observe out) 245) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6458164) [(2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244) [slice (SourceRefinement_MLDSAAdapter.observe out) 245] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5034454) [(2,2,6458164); (2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 245] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,5034454); (2,2,6458164); (2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 245] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 245] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 245] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 245] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,6458164); (2,1,3974485)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 244; slice (SourceRefinement_MLDSAAdapter.observe out) 245] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_245 /states_245 /=.
qed.

(* CONTROL: LEAF_COORDINATE_245 *)
lemma leaf_245_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (245+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 245 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 245)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 245) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 245) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 245 SourceRefinement_MLDSAAdapter.leaf_index_245.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_245_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_245 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_245 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 245) 256 (SplitTree_MLDSAData.path 245)
    (states_245 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 245) 256
  (SplitTree_MLDSAData.path 245) (states_245 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_246 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246;
   slice (SourceRefinement_MLDSAAdapter.observe out) 246].

lemma path_shape_246 : SplitTree_MLDSAData.path 246 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,4606686)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_246 /=. qed.

lemma states_first_246 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_246 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_246 /first_state /slice /=. qed.

lemma states_last_246 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_246 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 246.
proof. by rewrite /states_246 /final_state /=. qed.

lemma leaf_246_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 246) (states_246 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 1 5034454
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_30_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 244 5034454 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 61 1 1922253
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_61 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_61_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 244 246 1922253 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 123 0 4606686
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_123 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_123_0.
have Efinal : edge_contract 8380417 2 1 246 246 4606686
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 246 246 4606686
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 246 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_246 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 246 246 4606686 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 246).
have T7 := trace_cons_intro 8380417 1 (2,1,4606686) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246) (slice (SourceRefinement_MLDSAAdapter.observe out) 246) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1922253) [(2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246) [slice (SourceRefinement_MLDSAAdapter.observe out) 246] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5034454) [(2,2,1922253); (2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 246] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,5034454); (2,2,1922253); (2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 246] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 246] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 246] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 246] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,4606686)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 246] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_246 /states_246 /=.
qed.

(* CONTROL: LEAF_COORDINATE_246 *)
lemma leaf_246_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (246+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 246 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 246)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 246) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 246) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 246 SourceRefinement_MLDSAAdapter.leaf_index_246.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_246_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_246 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_246 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 246) 256 (SplitTree_MLDSAData.path 246)
    (states_246 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 246) 256
  (SplitTree_MLDSAData.path 246) (states_246 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_247 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246;
   slice (SourceRefinement_MLDSAAdapter.observe out) 247].

lemma path_shape_247 : SplitTree_MLDSAData.path 247 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,3773731)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_247 /=. qed.

lemma states_first_247 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_247 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_247 /first_state /slice /=. qed.

lemma states_last_247 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_247 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 247.
proof. by rewrite /states_247 /final_state /=. qed.

lemma leaf_247_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 247) (states_247 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 0 2283733
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_15_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 240 2283733 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 30 1 5034454
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_30_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 240 244 5034454 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 61 1 1922253
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_61 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_61_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 244 246 1922253 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 123 1 3773731
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_123 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_123_1.
have Efinal : edge_contract 8380417 2 1 246 247 3773731
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 246 247 3773731
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 247 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_247 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 246 247 3773731 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 247).
have T7 := trace_cons_intro 8380417 1 (2,1,3773731) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246) (slice (SourceRefinement_MLDSAAdapter.observe out) 247) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1922253) [(2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246) [slice (SourceRefinement_MLDSAAdapter.observe out) 247] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5034454) [(2,2,1922253); (2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 247] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2283733) [(2,4,5034454); (2,2,1922253); (2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 247] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 247] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 247] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 247] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,2283733); (2,4,5034454); (2,2,1922253); (2,1,3773731)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 244; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 246; slice (SourceRefinement_MLDSAAdapter.observe out) 247] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_247 /states_247 /=.
qed.

(* CONTROL: LEAF_COORDINATE_247 *)
lemma leaf_247_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (247+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 247 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 247)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 247) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 247) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 247 SourceRefinement_MLDSAAdapter.leaf_index_247.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_247_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_247 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_247 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 247) 256 (SplitTree_MLDSAData.path 247)
    (states_247 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 247) 256
  (SplitTree_MLDSAData.path 247) (states_247 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_248 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe out) 248].

lemma path_shape_248 : SplitTree_MLDSAData.path 248 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,1900052)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_248 /=. qed.

lemma states_first_248 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_248 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_248 /first_state /slice /=. qed.

lemma states_last_248 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_248 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 248.
proof. by rewrite /states_248 /final_state /=. qed.

lemma leaf_248_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 248) (states_248 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 0 1858416
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_31_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 248 1858416 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 62 0 6143691
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_62 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_62_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 248 248 6143691 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 124 0 1900052
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_124 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_124_0.
have Efinal : edge_contract 8380417 2 1 248 248 1900052
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 248 248 1900052
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 248 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_248 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 248 248 1900052 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 248).
have T7 := trace_cons_intro 8380417 1 (2,1,1900052) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248) (slice (SourceRefinement_MLDSAAdapter.observe out) 248) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6143691) [(2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248) [slice (SourceRefinement_MLDSAAdapter.observe out) 248] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1858416) [(2,2,6143691); (2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 248] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,1858416); (2,2,6143691); (2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 248] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 248] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 248] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 248] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,1900052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 248] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_248 /states_248 /=.
qed.

(* CONTROL: LEAF_COORDINATE_248 *)
lemma leaf_248_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (248+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 248 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 248)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 248) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 248) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 248 SourceRefinement_MLDSAAdapter.leaf_index_248.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_248_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_248 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_248 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 248) 256 (SplitTree_MLDSAData.path 248)
    (states_248 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 248) 256
  (SplitTree_MLDSAData.path 248) (states_248 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_249 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe out) 249].

lemma path_shape_249 : SplitTree_MLDSAData.path 249 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,6480365)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_249 /=. qed.

lemma states_first_249 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_249 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_249 /first_state /slice /=. qed.

lemma states_last_249 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_249 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 249.
proof. by rewrite /states_249 /final_state /=. qed.

lemma leaf_249_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 249) (states_249 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 0 1858416
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_31_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 248 1858416 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 62 0 6143691
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_62 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_62_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 248 248 6143691 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 124 1 6480365
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_124 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_124_1.
have Efinal : edge_contract 8380417 2 1 248 249 6480365
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 248 249 6480365
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 249 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_249 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 248 249 6480365 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 249).
have T7 := trace_cons_intro 8380417 1 (2,1,6480365) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248) (slice (SourceRefinement_MLDSAAdapter.observe out) 249) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6143691) [(2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248) [slice (SourceRefinement_MLDSAAdapter.observe out) 249] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1858416) [(2,2,6143691); (2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 249] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,1858416); (2,2,6143691); (2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 249] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 249] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 249] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 249] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,6143691); (2,1,6480365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 248; slice (SourceRefinement_MLDSAAdapter.observe out) 249] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_249 /states_249 /=.
qed.

(* CONTROL: LEAF_COORDINATE_249 *)
lemma leaf_249_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (249+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 249 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 249)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 249) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 249) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 249 SourceRefinement_MLDSAAdapter.leaf_index_249.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_249_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_249 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_249 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 249) 256 (SplitTree_MLDSAData.path 249)
    (states_249 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 249) 256
  (SplitTree_MLDSAData.path 249) (states_249 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_250 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250;
   slice (SourceRefinement_MLDSAAdapter.observe out) 250].

lemma path_shape_250 : SplitTree_MLDSAData.path 250 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,7598542)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_250 /=. qed.

lemma states_first_250 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_250 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_250 /first_state /slice /=. qed.

lemma states_last_250 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_250 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 250.
proof. by rewrite /states_250 /final_state /=. qed.

lemma leaf_250_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 250) (states_250 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 0 1858416
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_31_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 248 1858416 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 62 1 2236726
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_62 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_62_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 248 250 2236726 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 125 0 7598542
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_125 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_125_0.
have Efinal : edge_contract 8380417 2 1 250 250 7598542
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 250 250 7598542
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 250 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_250 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 250 250 7598542 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 250).
have T7 := trace_cons_intro 8380417 1 (2,1,7598542) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250) (slice (SourceRefinement_MLDSAAdapter.observe out) 250) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2236726) [(2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250) [slice (SourceRefinement_MLDSAAdapter.observe out) 250] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1858416) [(2,2,2236726); (2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 250] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,1858416); (2,2,2236726); (2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 250] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 250] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 250] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 250] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,7598542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 250] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_250 /states_250 /=.
qed.

(* CONTROL: LEAF_COORDINATE_250 *)
lemma leaf_250_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (250+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 250 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 250)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 250) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 250) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 250 SourceRefinement_MLDSAAdapter.leaf_index_250.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_250_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_250 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_250 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 250) 256 (SplitTree_MLDSAData.path 250)
    (states_250 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 250) 256
  (SplitTree_MLDSAData.path 250) (states_250 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_251 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250;
   slice (SourceRefinement_MLDSAAdapter.observe out) 251].

lemma path_shape_251 : SplitTree_MLDSAData.path 251 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,781875)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_251 /=. qed.

lemma states_first_251 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_251 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_251 /first_state /slice /=. qed.

lemma states_last_251 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_251 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 251.
proof. by rewrite /states_251 /final_state /=. qed.

lemma leaf_251_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 251) (states_251 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 0 1858416
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_31_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 248 1858416 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 62 1 2236726
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_62 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_62_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 248 250 2236726 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 125 1 781875
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_125 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_125_1.
have Efinal : edge_contract 8380417 2 1 250 251 781875
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 250 251 781875
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 251 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_251 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 250 251 781875 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 251).
have T7 := trace_cons_intro 8380417 1 (2,1,781875) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250) (slice (SourceRefinement_MLDSAAdapter.observe out) 251) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2236726) [(2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250) [slice (SourceRefinement_MLDSAAdapter.observe out) 251] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1858416) [(2,2,2236726); (2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 251] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,1858416); (2,2,2236726); (2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 251] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 251] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 251] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 251] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,1858416); (2,2,2236726); (2,1,781875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 250; slice (SourceRefinement_MLDSAAdapter.observe out) 251] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_251 /states_251 /=.
qed.

(* CONTROL: LEAF_COORDINATE_251 *)
lemma leaf_251_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (251+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 251 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 251)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 251) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 251) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 251 SourceRefinement_MLDSAAdapter.leaf_index_251.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_251_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_251 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_251 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 251) 256 (SplitTree_MLDSAData.path 251)
    (states_251 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 251) 256
  (SplitTree_MLDSAData.path 251) (states_251 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_252 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252;
   slice (SourceRefinement_MLDSAAdapter.observe out) 252].

lemma path_shape_252 : SplitTree_MLDSAData.path 252 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,1054478)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_252 /=. qed.

lemma states_first_252 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_252 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_252 /first_state /slice /=. qed.

lemma states_last_252 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_252 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 252.
proof. by rewrite /states_252 /final_state /=. qed.

lemma leaf_252_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 252) (states_252 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 1 6522001
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_31_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 252 6522001 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 63 0 1744507
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_63 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_63_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 252 252 1744507 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 126 0 1054478
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_126 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_126_0.
have Efinal : edge_contract 8380417 2 1 252 252 1054478
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 252 252 1054478
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 252 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_252 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 252 252 1054478 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 252).
have T7 := trace_cons_intro 8380417 1 (2,1,1054478) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252) (slice (SourceRefinement_MLDSAAdapter.observe out) 252) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1744507) [(2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252) [slice (SourceRefinement_MLDSAAdapter.observe out) 252] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6522001) [(2,2,1744507); (2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 252] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,6522001); (2,2,1744507); (2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 252] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 252] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 252] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 252] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,1054478)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 252] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_252 /states_252 /=.
qed.

(* CONTROL: LEAF_COORDINATE_252 *)
lemma leaf_252_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (252+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 252 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 252)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 252) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 252) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 252 SourceRefinement_MLDSAAdapter.leaf_index_252.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_252_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_252 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_252 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 252) 256 (SplitTree_MLDSAData.path 252)
    (states_252 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 252) 256
  (SplitTree_MLDSAData.path 252) (states_252 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_253 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252;
   slice (SourceRefinement_MLDSAAdapter.observe out) 253].

lemma path_shape_253 : SplitTree_MLDSAData.path 253 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,7325939)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_253 /=. qed.

lemma states_first_253 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_253 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_253 /first_state /slice /=. qed.

lemma states_last_253 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_253 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 253.
proof. by rewrite /states_253 /final_state /=. qed.

lemma leaf_253_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 253) (states_253 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 1 6522001
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_31_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 252 6522001 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 63 0 1744507
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_63 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_63_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 252 252 1744507 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 126 1 7325939
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_126 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_126_1.
have Efinal : edge_contract 8380417 2 1 252 253 7325939
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 252 253 7325939
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 253 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_253 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 252 253 7325939 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 253).
have T7 := trace_cons_intro 8380417 1 (2,1,7325939) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252) (slice (SourceRefinement_MLDSAAdapter.observe out) 253) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1744507) [(2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252) [slice (SourceRefinement_MLDSAAdapter.observe out) 253] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6522001) [(2,2,1744507); (2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 253] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,6522001); (2,2,1744507); (2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 253] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 253] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 253] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 253] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,1744507); (2,1,7325939)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 252; slice (SourceRefinement_MLDSAAdapter.observe out) 253] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_253 /states_253 /=.
qed.

(* CONTROL: LEAF_COORDINATE_253 *)
lemma leaf_253_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (253+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 253 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 253)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 253) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 253) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 253 SourceRefinement_MLDSAAdapter.leaf_index_253.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_253_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_253 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_253 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 253) 256 (SplitTree_MLDSAData.path 253)
    (states_253 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 253) 256
  (SplitTree_MLDSAData.path 253) (states_253 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_254 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254;
   slice (SourceRefinement_MLDSAAdapter.observe out) 254].

lemma path_shape_254 : SplitTree_MLDSAData.path 254 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,7648983)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_254 /=. qed.

lemma states_first_254 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_254 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_254 /first_state /slice /=. qed.

lemma states_last_254 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_254 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 254.
proof. by rewrite /states_254 /final_state /=. qed.

lemma leaf_254_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 254) (states_254 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 1 6522001
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_31_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 252 6522001 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 63 1 6635910
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_63 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_63_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 252 254 6635910 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 127 0 7648983
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_127 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_127_0.
have Efinal : edge_contract 8380417 2 1 254 254 7648983
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 254 254 7648983
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 254 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_254 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 254 254 7648983 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 254).
have T7 := trace_cons_intro 8380417 1 (2,1,7648983) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254) (slice (SourceRefinement_MLDSAAdapter.observe out) 254) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6635910) [(2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254) [slice (SourceRefinement_MLDSAAdapter.observe out) 254] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6522001) [(2,2,6635910); (2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 254] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,6522001); (2,2,6635910); (2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 254] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 254] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 254] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 254] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,7648983)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 254] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_254 /states_254 /=.
qed.

(* CONTROL: LEAF_COORDINATE_254 *)
lemma leaf_254_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (254+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 254 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 254)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 254) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 254) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 254 SourceRefinement_MLDSAAdapter.leaf_index_254.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_254_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_254 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_254 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 254) 256 (SplitTree_MLDSAData.path 254)
    (states_254 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 254) 256
  (SplitTree_MLDSAData.path 254) (states_254 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_255 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254;
   slice (SourceRefinement_MLDSAAdapter.observe out) 255].

lemma path_shape_255 : SplitTree_MLDSAData.path 255 = [(2,128,3572223); (2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,731434)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_255 /=. qed.

lemma states_first_255 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_255 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_255 /first_state /slice /=. qed.

lemma states_last_255 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_255 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 255.
proof. by rewrite /states_255 /final_state /=. qed.

lemma leaf_255_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 255) (states_255 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 1 4618904
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_1_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 192 4618904 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 1 3201430
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_3_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 224 3201430 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 7 1 1221177
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_7_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 224 240 1221177 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 15 1 6096684
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_15_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 240 248 6096684 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 31 1 6522001
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_31_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 248 252 6522001 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 63 1 6635910
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_63 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_63_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 252 254 6635910 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 127 1 731434
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_127 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_127_1.
have Efinal : edge_contract 8380417 2 1 254 255 731434
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 254 255 731434
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 255 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_255 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 254 255 731434 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 255).
have T7 := trace_cons_intro 8380417 1 (2,1,731434) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254) (slice (SourceRefinement_MLDSAAdapter.observe out) 255) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6635910) [(2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254) [slice (SourceRefinement_MLDSAAdapter.observe out) 255] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6522001) [(2,2,6635910); (2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 255] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6096684) [(2,4,6522001); (2,2,6635910); (2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 255] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1221177) [(2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 255] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201430) [(2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 255] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 255] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,3201430); (2,16,1221177); (2,8,6096684); (2,4,6522001); (2,2,6635910); (2,1,731434)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 224; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 240; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 248; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 252; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 254; slice (SourceRefinement_MLDSAAdapter.observe out) 255] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_255 /states_255 /=.
qed.

(* CONTROL: LEAF_COORDINATE_255 *)
lemma leaf_255_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (255+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 255 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 255)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 255) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 255) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 255 SourceRefinement_MLDSAAdapter.leaf_index_255.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_255_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_255 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_255 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 255) 256 (SplitTree_MLDSAData.path 255)
    (states_255 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 255) 256
  (SplitTree_MLDSAData.path 255) (states_255 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_224_256_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 224<=k<256 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=224) => E224.
+ rewrite E224 /=; exact (leaf_224_refinement ap out trace Hrelation).
case (k=225) => E225.
+ rewrite E225 /=; exact (leaf_225_refinement ap out trace Hrelation).
case (k=226) => E226.
+ rewrite E226 /=; exact (leaf_226_refinement ap out trace Hrelation).
case (k=227) => E227.
+ rewrite E227 /=; exact (leaf_227_refinement ap out trace Hrelation).
case (k=228) => E228.
+ rewrite E228 /=; exact (leaf_228_refinement ap out trace Hrelation).
case (k=229) => E229.
+ rewrite E229 /=; exact (leaf_229_refinement ap out trace Hrelation).
case (k=230) => E230.
+ rewrite E230 /=; exact (leaf_230_refinement ap out trace Hrelation).
case (k=231) => E231.
+ rewrite E231 /=; exact (leaf_231_refinement ap out trace Hrelation).
case (k=232) => E232.
+ rewrite E232 /=; exact (leaf_232_refinement ap out trace Hrelation).
case (k=233) => E233.
+ rewrite E233 /=; exact (leaf_233_refinement ap out trace Hrelation).
case (k=234) => E234.
+ rewrite E234 /=; exact (leaf_234_refinement ap out trace Hrelation).
case (k=235) => E235.
+ rewrite E235 /=; exact (leaf_235_refinement ap out trace Hrelation).
case (k=236) => E236.
+ rewrite E236 /=; exact (leaf_236_refinement ap out trace Hrelation).
case (k=237) => E237.
+ rewrite E237 /=; exact (leaf_237_refinement ap out trace Hrelation).
case (k=238) => E238.
+ rewrite E238 /=; exact (leaf_238_refinement ap out trace Hrelation).
case (k=239) => E239.
+ rewrite E239 /=; exact (leaf_239_refinement ap out trace Hrelation).
case (k=240) => E240.
+ rewrite E240 /=; exact (leaf_240_refinement ap out trace Hrelation).
case (k=241) => E241.
+ rewrite E241 /=; exact (leaf_241_refinement ap out trace Hrelation).
case (k=242) => E242.
+ rewrite E242 /=; exact (leaf_242_refinement ap out trace Hrelation).
case (k=243) => E243.
+ rewrite E243 /=; exact (leaf_243_refinement ap out trace Hrelation).
case (k=244) => E244.
+ rewrite E244 /=; exact (leaf_244_refinement ap out trace Hrelation).
case (k=245) => E245.
+ rewrite E245 /=; exact (leaf_245_refinement ap out trace Hrelation).
case (k=246) => E246.
+ rewrite E246 /=; exact (leaf_246_refinement ap out trace Hrelation).
case (k=247) => E247.
+ rewrite E247 /=; exact (leaf_247_refinement ap out trace Hrelation).
case (k=248) => E248.
+ rewrite E248 /=; exact (leaf_248_refinement ap out trace Hrelation).
case (k=249) => E249.
+ rewrite E249 /=; exact (leaf_249_refinement ap out trace Hrelation).
case (k=250) => E250.
+ rewrite E250 /=; exact (leaf_250_refinement ap out trace Hrelation).
case (k=251) => E251.
+ rewrite E251 /=; exact (leaf_251_refinement ap out trace Hrelation).
case (k=252) => E252.
+ rewrite E252 /=; exact (leaf_252_refinement ap out trace Hrelation).
case (k=253) => E253.
+ rewrite E253 /=; exact (leaf_253_refinement ap out trace Hrelation).
case (k=254) => E254.
+ rewrite E254 /=; exact (leaf_254_refinement ap out trace Hrelation).
have -> : k=255 by smt().
rewrite /=; exact (leaf_255_refinement ap out trace Hrelation).
qed.
