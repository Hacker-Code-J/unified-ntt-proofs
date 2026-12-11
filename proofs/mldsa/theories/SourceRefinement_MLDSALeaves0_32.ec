require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_0 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe out) 0].

lemma path_shape_0 : SplitTree_MLDSAData.path 0 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,1753)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_0 /=. qed.

lemma states_first_0 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_0 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_0 /first_state /slice /=. qed.

lemma states_last_0 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_0 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 0.
proof. by rewrite /states_0 /final_state /=. qed.

lemma leaf_0_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 0) (states_0 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 0 3602218
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_0_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 0 3602218 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 0 0 3073009
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_0_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 0 0 3073009 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 0 0 1753
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_0_0.
have Efinal : edge_contract 8380417 2 1 0 0 1753
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 0 0 1753
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 0 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_0 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 0 0 1753 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 0).
have T7 := trace_cons_intro 8380417 1 (2,1,1753) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0) (slice (SourceRefinement_MLDSAAdapter.observe out) 0) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3073009) [(2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0) [slice (SourceRefinement_MLDSAAdapter.observe out) 0] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3602218) [(2,2,3073009); (2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 0] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,3602218); (2,2,3073009); (2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 0] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 0] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 0] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 0] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,1753)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 0] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_0 /states_0 /=.
qed.

(* CONTROL: LEAF_COORDINATE_0 *)
lemma leaf_0_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (0+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 0 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 0)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 0) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 0) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 0 SourceRefinement_MLDSAAdapter.leaf_index_0.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_0_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_0 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_0 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 0) 256 (SplitTree_MLDSAData.path 0)
    (states_0 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 0) 256
  (SplitTree_MLDSAData.path 0) (states_0 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_1 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe out) 1].

lemma path_shape_1 : SplitTree_MLDSAData.path 1 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,8378664)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_1 /=. qed.

lemma states_first_1 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_1 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_1 /first_state /slice /=. qed.

lemma states_last_1 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_1 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 1.
proof. by rewrite /states_1 /final_state /=. qed.

lemma leaf_1_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 1) (states_1 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 0 3602218
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_0_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 0 3602218 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 0 0 3073009
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_0_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 0 0 3073009 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 0 1 8378664
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_0_1.
have Efinal : edge_contract 8380417 2 1 0 1 8378664
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 0 1 8378664
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 1 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_1 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 0 1 8378664 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 1).
have T7 := trace_cons_intro 8380417 1 (2,1,8378664) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0) (slice (SourceRefinement_MLDSAAdapter.observe out) 1) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3073009) [(2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0) [slice (SourceRefinement_MLDSAAdapter.observe out) 1] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3602218) [(2,2,3073009); (2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 1] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,3602218); (2,2,3073009); (2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 1] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 1] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 1] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 1] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,3073009); (2,1,8378664)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 0; slice (SourceRefinement_MLDSAAdapter.observe out) 1] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_1 /states_1 /=.
qed.

(* CONTROL: LEAF_COORDINATE_1 *)
lemma leaf_1_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (1+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 1 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 1)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 1) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 1) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 1 SourceRefinement_MLDSAAdapter.leaf_index_1.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_1_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_1 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_1 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 1) 256 (SplitTree_MLDSAData.path 1)
    (states_1 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 1) 256
  (SplitTree_MLDSAData.path 1) (states_1 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_2 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2;
   slice (SourceRefinement_MLDSAAdapter.observe out) 2].

lemma path_shape_2 : SplitTree_MLDSAData.path 2 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,6444997)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_2 /=. qed.

lemma states_first_2 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_2 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_2 /first_state /slice /=. qed.

lemma states_last_2 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_2 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 2.
proof. by rewrite /states_2 /final_state /=. qed.

lemma leaf_2_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 2) (states_2 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 0 3602218
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_0_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 0 3602218 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 0 1 5307408
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_0_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 0 2 5307408 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 1 0 6444997
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_1_0.
have Efinal : edge_contract 8380417 2 1 2 2 6444997
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 2 2 6444997
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 2 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_2 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 2 2 6444997 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 2).
have T7 := trace_cons_intro 8380417 1 (2,1,6444997) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2) (slice (SourceRefinement_MLDSAAdapter.observe out) 2) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5307408) [(2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2) [slice (SourceRefinement_MLDSAAdapter.observe out) 2] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3602218) [(2,2,5307408); (2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 2] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,3602218); (2,2,5307408); (2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 2] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 2] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 2] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 2] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,6444997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 2] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_2 /states_2 /=.
qed.

(* CONTROL: LEAF_COORDINATE_2 *)
lemma leaf_2_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (2+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 2 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 2)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 2) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 2) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 2 SourceRefinement_MLDSAAdapter.leaf_index_2.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_2_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_2 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_2 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 2) 256 (SplitTree_MLDSAData.path 2)
    (states_2 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 2) 256
  (SplitTree_MLDSAData.path 2) (states_2 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_3 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2;
   slice (SourceRefinement_MLDSAAdapter.observe out) 3].

lemma path_shape_3 : SplitTree_MLDSAData.path 3 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,1935420)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_3 /=. qed.

lemma states_first_3 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_3 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_3 /first_state /slice /=. qed.

lemma states_last_3 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_3 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 3.
proof. by rewrite /states_3 /final_state /=. qed.

lemma leaf_3_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 3) (states_3 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 0 3602218
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_0_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 0 3602218 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 0 1 5307408
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_0_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 0 2 5307408 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 1 1 1935420
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_1_1.
have Efinal : edge_contract 8380417 2 1 2 3 1935420
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 2 3 1935420
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 3 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_3 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 2 3 1935420 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 3).
have T7 := trace_cons_intro 8380417 1 (2,1,1935420) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2) (slice (SourceRefinement_MLDSAAdapter.observe out) 3) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5307408) [(2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2) [slice (SourceRefinement_MLDSAAdapter.observe out) 3] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3602218) [(2,2,5307408); (2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 3] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,3602218); (2,2,5307408); (2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 3] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 3] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 3] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 3] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,3602218); (2,2,5307408); (2,1,1935420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 2; slice (SourceRefinement_MLDSAAdapter.observe out) 3] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_3 /states_3 /=.
qed.

(* CONTROL: LEAF_COORDINATE_3 *)
lemma leaf_3_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (3+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 3 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 3)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 3) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 3) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 3 SourceRefinement_MLDSAAdapter.leaf_index_3.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_3_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_3 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_3 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 3) 256 (SplitTree_MLDSAData.path 3)
    (states_3 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 3) 256
  (SplitTree_MLDSAData.path 3) (states_3 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_4 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4;
   slice (SourceRefinement_MLDSAAdapter.observe out) 4].

lemma path_shape_4 : SplitTree_MLDSAData.path 4 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,5720892)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_4 /=. qed.

lemma states_first_4 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_4 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_4 /first_state /slice /=. qed.

lemma states_last_4 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_4 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 4.
proof. by rewrite /states_4 /final_state /=. qed.

lemma leaf_4_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 4) (states_4 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 1 4778199
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_0_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 4 4778199 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 1 0 1277625
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_1_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 4 4 1277625 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 2 0 5720892
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_2_0.
have Efinal : edge_contract 8380417 2 1 4 4 5720892
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 4 4 5720892
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 4 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_4 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 4 4 5720892 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 4).
have T7 := trace_cons_intro 8380417 1 (2,1,5720892) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4) (slice (SourceRefinement_MLDSAAdapter.observe out) 4) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1277625) [(2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4) [slice (SourceRefinement_MLDSAAdapter.observe out) 4] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4778199) [(2,2,1277625); (2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 4] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,4778199); (2,2,1277625); (2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 4] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 4] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 4] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 4] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,5720892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 4] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_4 /states_4 /=.
qed.

(* CONTROL: LEAF_COORDINATE_4 *)
lemma leaf_4_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (4+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 4 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 4)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 4) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 4) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 4 SourceRefinement_MLDSAAdapter.leaf_index_4.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_4_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_4 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_4 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 4) 256 (SplitTree_MLDSAData.path 4)
    (states_4 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 4) 256
  (SplitTree_MLDSAData.path 4) (states_4 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_5 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4;
   slice (SourceRefinement_MLDSAAdapter.observe out) 5].

lemma path_shape_5 : SplitTree_MLDSAData.path 5 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,2659525)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_5 /=. qed.

lemma states_first_5 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_5 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_5 /first_state /slice /=. qed.

lemma states_last_5 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_5 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 5.
proof. by rewrite /states_5 /final_state /=. qed.

lemma leaf_5_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 5) (states_5 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 1 4778199
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_0_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 4 4778199 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 1 0 1277625
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_1_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 4 4 1277625 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 2 1 2659525
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_2_1.
have Efinal : edge_contract 8380417 2 1 4 5 2659525
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 4 5 2659525
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 5 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_5 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 4 5 2659525 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 5).
have T7 := trace_cons_intro 8380417 1 (2,1,2659525) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4) (slice (SourceRefinement_MLDSAAdapter.observe out) 5) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1277625) [(2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4) [slice (SourceRefinement_MLDSAAdapter.observe out) 5] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4778199) [(2,2,1277625); (2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 5] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,4778199); (2,2,1277625); (2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 5] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 5] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 5] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 5] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,1277625); (2,1,2659525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 4; slice (SourceRefinement_MLDSAAdapter.observe out) 5] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_5 /states_5 /=.
qed.

(* CONTROL: LEAF_COORDINATE_5 *)
lemma leaf_5_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (5+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 5 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 5)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 5) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 5) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 5 SourceRefinement_MLDSAAdapter.leaf_index_5.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_5_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_5 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_5 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 5) 256 (SplitTree_MLDSAData.path 5)
    (states_5 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 5) 256
  (SplitTree_MLDSAData.path 5) (states_5 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_6 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6;
   slice (SourceRefinement_MLDSAAdapter.observe out) 6].

lemma path_shape_6 : SplitTree_MLDSAData.path 6 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,6924527)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_6 /=. qed.

lemma states_first_6 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_6 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_6 /first_state /slice /=. qed.

lemma states_last_6 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_6 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 6.
proof. by rewrite /states_6 /final_state /=. qed.

lemma leaf_6_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 6) (states_6 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 1 4778199
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_0_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 4 4778199 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 1 1 7102792
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_1_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 4 6 7102792 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 3 0 6924527
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_3_0.
have Efinal : edge_contract 8380417 2 1 6 6 6924527
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 6 6 6924527
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 6 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_6 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 6 6 6924527 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 6).
have T7 := trace_cons_intro 8380417 1 (2,1,6924527) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6) (slice (SourceRefinement_MLDSAAdapter.observe out) 6) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7102792) [(2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6) [slice (SourceRefinement_MLDSAAdapter.observe out) 6] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4778199) [(2,2,7102792); (2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 6] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,4778199); (2,2,7102792); (2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 6] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 6] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 6] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 6] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,6924527)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 6] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_6 /states_6 /=.
qed.

(* CONTROL: LEAF_COORDINATE_6 *)
lemma leaf_6_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (6+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 6 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 6)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 6) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 6) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 6 SourceRefinement_MLDSAAdapter.leaf_index_6.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_6_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_6 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_6 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 6) 256 (SplitTree_MLDSAData.path 6)
    (states_6 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 6) 256
  (SplitTree_MLDSAData.path 6) (states_6 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_7 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6;
   slice (SourceRefinement_MLDSAAdapter.observe out) 7].

lemma path_shape_7 : SplitTree_MLDSAData.path 7 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,1455890)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_7 /=. qed.

lemma states_first_7 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_7 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_7 /first_state /slice /=. qed.

lemma states_last_7 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_7 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 7.
proof. by rewrite /states_7 /final_state /=. qed.

lemma leaf_7_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 7) (states_7 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 0 5010068
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_0_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 0 5010068 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 0 1 4778199
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_0_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 0 4 4778199 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 1 1 7102792
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_1_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 4 6 7102792 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 3 1 1455890
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_3_1.
have Efinal : edge_contract 8380417 2 1 6 7 1455890
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 6 7 1455890
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 7 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_7 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 6 7 1455890 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 7).
have T7 := trace_cons_intro 8380417 1 (2,1,1455890) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6) (slice (SourceRefinement_MLDSAAdapter.observe out) 7) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7102792) [(2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6) [slice (SourceRefinement_MLDSAAdapter.observe out) 7] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4778199) [(2,2,7102792); (2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 7] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5010068) [(2,4,4778199); (2,2,7102792); (2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 7] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 7] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 7] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 7] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,5010068); (2,4,4778199); (2,2,7102792); (2,1,1455890)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 4; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 6; slice (SourceRefinement_MLDSAAdapter.observe out) 7] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_7 /states_7 /=.
qed.

(* CONTROL: LEAF_COORDINATE_7 *)
lemma leaf_7_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (7+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 7 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 7)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 7) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 7) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 7 SourceRefinement_MLDSAAdapter.leaf_index_7.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_7_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_7 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_7 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 7) 256 (SplitTree_MLDSAData.path 7)
    (states_7 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 7) 256
  (SplitTree_MLDSAData.path 7) (states_7 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_8 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe out) 8].

lemma path_shape_8 : SplitTree_MLDSAData.path 8 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,2660408)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_8 /=. qed.

lemma states_first_8 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_8 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_8 /first_state /slice /=. qed.

lemma states_last_8 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_8 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 8.
proof. by rewrite /states_8 /final_state /=. qed.

lemma leaf_8_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 8) (states_8 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 0 3182878
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_1_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 8 3182878 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 2 0 5744944
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_2_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 8 8 5744944 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 4 0 2660408
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_4_0.
have Efinal : edge_contract 8380417 2 1 8 8 2660408
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 8 8 2660408
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 8 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_8 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 8 8 2660408 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 8).
have T7 := trace_cons_intro 8380417 1 (2,1,2660408) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8) (slice (SourceRefinement_MLDSAAdapter.observe out) 8) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5744944) [(2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8) [slice (SourceRefinement_MLDSAAdapter.observe out) 8] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3182878) [(2,2,5744944); (2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 8] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,3182878); (2,2,5744944); (2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 8] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 8] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 8] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 8] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,2660408)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 8] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_8 /states_8 /=.
qed.

(* CONTROL: LEAF_COORDINATE_8 *)
lemma leaf_8_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (8+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 8 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 8)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 8) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 8) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 8 SourceRefinement_MLDSAAdapter.leaf_index_8.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_8_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_8 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_8 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 8) 256 (SplitTree_MLDSAData.path 8)
    (states_8 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 8) 256
  (SplitTree_MLDSAData.path 8) (states_8 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_9 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe out) 9].

lemma path_shape_9 : SplitTree_MLDSAData.path 9 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,5720009)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_9 /=. qed.

lemma states_first_9 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_9 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_9 /first_state /slice /=. qed.

lemma states_last_9 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_9 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 9.
proof. by rewrite /states_9 /final_state /=. qed.

lemma leaf_9_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 9) (states_9 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 0 3182878
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_1_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 8 3182878 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 2 0 5744944
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_2_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 8 8 5744944 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 4 1 5720009
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_4_1.
have Efinal : edge_contract 8380417 2 1 8 9 5720009
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 8 9 5720009
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 9 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_9 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 8 9 5720009 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 9).
have T7 := trace_cons_intro 8380417 1 (2,1,5720009) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8) (slice (SourceRefinement_MLDSAAdapter.observe out) 9) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5744944) [(2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8) [slice (SourceRefinement_MLDSAAdapter.observe out) 9] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3182878) [(2,2,5744944); (2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 9] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,3182878); (2,2,5744944); (2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 9] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 9] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 9] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 9] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,5744944); (2,1,5720009)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 8; slice (SourceRefinement_MLDSAAdapter.observe out) 9] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_9 /states_9 /=.
qed.

(* CONTROL: LEAF_COORDINATE_9 *)
lemma leaf_9_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (9+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 9 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 9)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 9) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 9) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 9 SourceRefinement_MLDSAAdapter.leaf_index_9.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_9_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_9 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_9 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 9) 256 (SplitTree_MLDSAData.path 9)
    (states_9 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 9) 256
  (SplitTree_MLDSAData.path 9) (states_9 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_10 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10;
   slice (SourceRefinement_MLDSAAdapter.observe out) 10].

lemma path_shape_10 : SplitTree_MLDSAData.path 10 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,6600190)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_10 /=. qed.

lemma states_first_10 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_10 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_10 /first_state /slice /=. qed.

lemma states_last_10 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_10 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 10.
proof. by rewrite /states_10 /final_state /=. qed.

lemma leaf_10_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 10) (states_10 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 0 3182878
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_1_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 8 3182878 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 2 1 2635473
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_2_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 8 10 2635473 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 5 0 6600190
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_5_0.
have Efinal : edge_contract 8380417 2 1 10 10 6600190
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 10 10 6600190
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 10 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_10 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 10 10 6600190 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 10).
have T7 := trace_cons_intro 8380417 1 (2,1,6600190) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10) (slice (SourceRefinement_MLDSAAdapter.observe out) 10) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2635473) [(2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10) [slice (SourceRefinement_MLDSAAdapter.observe out) 10] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3182878) [(2,2,2635473); (2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 10] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,3182878); (2,2,2635473); (2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 10] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 10] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 10] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 10] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,6600190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 10] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_10 /states_10 /=.
qed.

(* CONTROL: LEAF_COORDINATE_10 *)
lemma leaf_10_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (10+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 10 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 10)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 10) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 10) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 10 SourceRefinement_MLDSAAdapter.leaf_index_10.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_10_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_10 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_10 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 10) 256 (SplitTree_MLDSAData.path 10)
    (states_10 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 10) 256
  (SplitTree_MLDSAData.path 10) (states_10 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_11 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10;
   slice (SourceRefinement_MLDSAAdapter.observe out) 11].

lemma path_shape_11 : SplitTree_MLDSAData.path 11 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,1780227)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_11 /=. qed.

lemma states_first_11 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_11 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_11 /first_state /slice /=. qed.

lemma states_last_11 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_11 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 11.
proof. by rewrite /states_11 /final_state /=. qed.

lemma leaf_11_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 11) (states_11 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 0 3182878
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_1_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 8 3182878 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 2 1 2635473
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_2_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 8 10 2635473 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 5 1 1780227
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_5_1.
have Efinal : edge_contract 8380417 2 1 10 11 1780227
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 10 11 1780227
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 11 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_11 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 10 11 1780227 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 11).
have T7 := trace_cons_intro 8380417 1 (2,1,1780227) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10) (slice (SourceRefinement_MLDSAAdapter.observe out) 11) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2635473) [(2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10) [slice (SourceRefinement_MLDSAAdapter.observe out) 11] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3182878) [(2,2,2635473); (2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 11] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,3182878); (2,2,2635473); (2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 11] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 11] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 11] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 11] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,3182878); (2,2,2635473); (2,1,1780227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 10; slice (SourceRefinement_MLDSAAdapter.observe out) 11] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_11 /states_11 /=.
qed.

(* CONTROL: LEAF_COORDINATE_11 *)
lemma leaf_11_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (11+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 11 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 11)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 11) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 11) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 11 SourceRefinement_MLDSAAdapter.leaf_index_11.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_11_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_11 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_11 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 11) 256 (SplitTree_MLDSAData.path 11)
    (states_11 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 11) 256
  (SplitTree_MLDSAData.path 11) (states_11 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_12 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12;
   slice (SourceRefinement_MLDSAAdapter.observe out) 12].

lemma path_shape_12 : SplitTree_MLDSAData.path 12 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,8321269)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_12 /=. qed.

lemma states_first_12 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_12 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_12 /first_state /slice /=. qed.

lemma states_last_12 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_12 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 12.
proof. by rewrite /states_12 /final_state /=. qed.

lemma leaf_12_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 12) (states_12 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 1 5197539
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_1_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 12 5197539 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 3 0 3852015
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_3_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 12 12 3852015 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 6 0 8321269
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_6_0.
have Efinal : edge_contract 8380417 2 1 12 12 8321269
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 12 12 8321269
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 12 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_12 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 12 12 8321269 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 12).
have T7 := trace_cons_intro 8380417 1 (2,1,8321269) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12) (slice (SourceRefinement_MLDSAAdapter.observe out) 12) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3852015) [(2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12) [slice (SourceRefinement_MLDSAAdapter.observe out) 12] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5197539) [(2,2,3852015); (2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 12] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,5197539); (2,2,3852015); (2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 12] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 12] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 12] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 12] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,8321269)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 12] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_12 /states_12 /=.
qed.

(* CONTROL: LEAF_COORDINATE_12 *)
lemma leaf_12_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (12+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 12 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 12)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 12) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 12) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 12 SourceRefinement_MLDSAAdapter.leaf_index_12.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_12_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_12 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_12 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 12) 256 (SplitTree_MLDSAData.path 12)
    (states_12 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 12) 256
  (SplitTree_MLDSAData.path 12) (states_12 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_13 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12;
   slice (SourceRefinement_MLDSAAdapter.observe out) 13].

lemma path_shape_13 : SplitTree_MLDSAData.path 13 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,59148)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_13 /=. qed.

lemma states_first_13 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_13 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_13 /first_state /slice /=. qed.

lemma states_last_13 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_13 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 13.
proof. by rewrite /states_13 /final_state /=. qed.

lemma leaf_13_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 13) (states_13 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 1 5197539
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_1_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 12 5197539 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 3 0 3852015
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_3_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 12 12 3852015 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 6 1 59148
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_6_1.
have Efinal : edge_contract 8380417 2 1 12 13 59148
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 12 13 59148
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 13 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_13 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 12 13 59148 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 13).
have T7 := trace_cons_intro 8380417 1 (2,1,59148) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12) (slice (SourceRefinement_MLDSAAdapter.observe out) 13) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3852015) [(2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12) [slice (SourceRefinement_MLDSAAdapter.observe out) 13] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5197539) [(2,2,3852015); (2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 13] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,5197539); (2,2,3852015); (2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 13] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 13] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 13] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 13] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,3852015); (2,1,59148)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 12; slice (SourceRefinement_MLDSAAdapter.observe out) 13] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_13 /states_13 /=.
qed.

(* CONTROL: LEAF_COORDINATE_13 *)
lemma leaf_13_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (13+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 13 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 13)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 13) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 13) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 13 SourceRefinement_MLDSAAdapter.leaf_index_13.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_13_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_13 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_13 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 13) 256 (SplitTree_MLDSAData.path 13)
    (states_13 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 13) 256
  (SplitTree_MLDSAData.path 13) (states_13 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_14 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14;
   slice (SourceRefinement_MLDSAAdapter.observe out) 14].

lemma path_shape_14 : SplitTree_MLDSAData.path 14 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,2772600)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_14 /=. qed.

lemma states_first_14 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_14 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_14 /first_state /slice /=. qed.

lemma states_last_14 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_14 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 14.
proof. by rewrite /states_14 /final_state /=. qed.

lemma leaf_14_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 14) (states_14 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 1 5197539
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_1_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 12 5197539 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 3 1 4528402
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_3_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 12 14 4528402 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 7 0 2772600
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_7_0.
have Efinal : edge_contract 8380417 2 1 14 14 2772600
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 14 14 2772600
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 14 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_14 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 14 14 2772600 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 14).
have T7 := trace_cons_intro 8380417 1 (2,1,2772600) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14) (slice (SourceRefinement_MLDSAAdapter.observe out) 14) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4528402) [(2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14) [slice (SourceRefinement_MLDSAAdapter.observe out) 14] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5197539) [(2,2,4528402); (2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 14] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,5197539); (2,2,4528402); (2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 14] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 14] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 14] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 14] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,2772600)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 14] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_14 /states_14 /=.
qed.

(* CONTROL: LEAF_COORDINATE_14 *)
lemma leaf_14_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (14+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 14 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 14)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 14) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 14) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 14 SourceRefinement_MLDSAAdapter.leaf_index_14.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_14_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_14 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_14 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 14) 256 (SplitTree_MLDSAData.path 14)
    (states_14 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 14) 256
  (SplitTree_MLDSAData.path 14) (states_14 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_15 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14;
   slice (SourceRefinement_MLDSAAdapter.observe out) 15].

lemma path_shape_15 : SplitTree_MLDSAData.path 15 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,5607817)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_15 /=. qed.

lemma states_first_15 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_15 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_15 /first_state /slice /=. qed.

lemma states_last_15 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_15 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 15.
proof. by rewrite /states_15 /final_state /=. qed.

lemma leaf_15_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 15) (states_15 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 0 7778734
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_0_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 0 7778734 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 0 1 3370349
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_0_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 0 8 3370349 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 1 1 5197539
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_1_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 8 12 5197539 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 3 1 4528402
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_3_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 12 14 4528402 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 7 1 5607817
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_7_1.
have Efinal : edge_contract 8380417 2 1 14 15 5607817
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 14 15 5607817
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 15 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_15 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 14 15 5607817 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 15).
have T7 := trace_cons_intro 8380417 1 (2,1,5607817) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14) (slice (SourceRefinement_MLDSAAdapter.observe out) 15) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4528402) [(2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14) [slice (SourceRefinement_MLDSAAdapter.observe out) 15] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5197539) [(2,2,4528402); (2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 15] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3370349) [(2,4,5197539); (2,2,4528402); (2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 15] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7778734) [(2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 15] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 15] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 15] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,7778734); (2,8,3370349); (2,4,5197539); (2,2,4528402); (2,1,5607817)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 8; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 12; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 14; slice (SourceRefinement_MLDSAAdapter.observe out) 15] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_15 /states_15 /=.
qed.

(* CONTROL: LEAF_COORDINATE_15 *)
lemma leaf_15_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (15+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 15 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 15)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 15) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 15) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 15 SourceRefinement_MLDSAAdapter.leaf_index_15.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_15_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_15 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_15 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 15) 256 (SplitTree_MLDSAData.path 15)
    (states_15 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 15) 256
  (SplitTree_MLDSAData.path 15) (states_15 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_16 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe out) 16].

lemma path_shape_16 : SplitTree_MLDSAData.path 16 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,1182243)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_16 /=. qed.

lemma states_first_16 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_16 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_16 /first_state /slice /=. qed.

lemma states_last_16 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_16 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 16.
proof. by rewrite /states_16 /final_state /=. qed.

lemma leaf_16_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 16) (states_16 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 0 2740543
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_2_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 16 2740543 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 4 0 4183372
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_4_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 16 16 4183372 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 8 0 1182243
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_8_0.
have Efinal : edge_contract 8380417 2 1 16 16 1182243
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 16 16 1182243
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 16 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_16 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 16 16 1182243 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 16).
have T7 := trace_cons_intro 8380417 1 (2,1,1182243) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16) (slice (SourceRefinement_MLDSAAdapter.observe out) 16) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4183372) [(2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16) [slice (SourceRefinement_MLDSAAdapter.observe out) 16] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2740543) [(2,2,4183372); (2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 16] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,2740543); (2,2,4183372); (2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 16] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 16] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 16] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 16] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,1182243)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 16] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_16 /states_16 /=.
qed.

(* CONTROL: LEAF_COORDINATE_16 *)
lemma leaf_16_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (16+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 16 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 16)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 16) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 16) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 16 SourceRefinement_MLDSAAdapter.leaf_index_16.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_16_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_16 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_16 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 16) 256 (SplitTree_MLDSAData.path 16)
    (states_16 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 16) 256
  (SplitTree_MLDSAData.path 16) (states_16 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_17 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe out) 17].

lemma path_shape_17 : SplitTree_MLDSAData.path 17 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,7198174)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_17 /=. qed.

lemma states_first_17 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_17 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_17 /first_state /slice /=. qed.

lemma states_last_17 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_17 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 17.
proof. by rewrite /states_17 /final_state /=. qed.

lemma leaf_17_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 17) (states_17 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 0 2740543
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_2_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 16 2740543 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 4 0 4183372
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_4_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 16 16 4183372 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 8 1 7198174
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_8_1.
have Efinal : edge_contract 8380417 2 1 16 17 7198174
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 16 17 7198174
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 17 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_17 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 16 17 7198174 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 17).
have T7 := trace_cons_intro 8380417 1 (2,1,7198174) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16) (slice (SourceRefinement_MLDSAAdapter.observe out) 17) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4183372) [(2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16) [slice (SourceRefinement_MLDSAAdapter.observe out) 17] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2740543) [(2,2,4183372); (2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 17] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,2740543); (2,2,4183372); (2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 17] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 17] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 17] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 17] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4183372); (2,1,7198174)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 16; slice (SourceRefinement_MLDSAAdapter.observe out) 17] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_17 /states_17 /=.
qed.

(* CONTROL: LEAF_COORDINATE_17 *)
lemma leaf_17_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (17+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 17 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 17)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 17) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 17) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 17 SourceRefinement_MLDSAAdapter.leaf_index_17.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_17_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_17 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_17 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 17) 256 (SplitTree_MLDSAData.path 17)
    (states_17 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 17) 256
  (SplitTree_MLDSAData.path 17) (states_17 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_18 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18;
   slice (SourceRefinement_MLDSAAdapter.observe out) 18].

lemma path_shape_18 : SplitTree_MLDSAData.path 18 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,87208)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_18 /=. qed.

lemma states_first_18 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_18 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_18 /first_state /slice /=. qed.

lemma states_last_18 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_18 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 18.
proof. by rewrite /states_18 /final_state /=. qed.

lemma leaf_18_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 18) (states_18 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 0 2740543
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_2_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 16 2740543 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 4 1 4197045
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_4_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 16 18 4197045 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 9 0 87208
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_9_0.
have Efinal : edge_contract 8380417 2 1 18 18 87208
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 18 18 87208
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 18 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_18 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 18 18 87208 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 18).
have T7 := trace_cons_intro 8380417 1 (2,1,87208) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18) (slice (SourceRefinement_MLDSAAdapter.observe out) 18) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4197045) [(2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18) [slice (SourceRefinement_MLDSAAdapter.observe out) 18] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2740543) [(2,2,4197045); (2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 18] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,2740543); (2,2,4197045); (2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 18] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 18] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 18] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 18] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,87208)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 18] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_18 /states_18 /=.
qed.

(* CONTROL: LEAF_COORDINATE_18 *)
lemma leaf_18_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (18+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 18 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 18)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 18) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 18) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 18 SourceRefinement_MLDSAAdapter.leaf_index_18.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_18_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_18 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_18 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 18) 256 (SplitTree_MLDSAData.path 18)
    (states_18 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 18) 256
  (SplitTree_MLDSAData.path 18) (states_18 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_19 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18;
   slice (SourceRefinement_MLDSAAdapter.observe out) 19].

lemma path_shape_19 : SplitTree_MLDSAData.path 19 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,8293209)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_19 /=. qed.

lemma states_first_19 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_19 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_19 /first_state /slice /=. qed.

lemma states_last_19 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_19 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 19.
proof. by rewrite /states_19 /final_state /=. qed.

lemma leaf_19_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 19) (states_19 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 0 2740543
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_2_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 16 2740543 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 4 1 4197045
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_4_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 16 18 4197045 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 9 1 8293209
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_9_1.
have Efinal : edge_contract 8380417 2 1 18 19 8293209
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 18 19 8293209
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 19 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_19 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 18 19 8293209 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 19).
have T7 := trace_cons_intro 8380417 1 (2,1,8293209) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18) (slice (SourceRefinement_MLDSAAdapter.observe out) 19) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4197045) [(2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18) [slice (SourceRefinement_MLDSAAdapter.observe out) 19] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2740543) [(2,2,4197045); (2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 19] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,2740543); (2,2,4197045); (2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 19] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 19] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 19] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 19] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,2740543); (2,2,4197045); (2,1,8293209)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 18; slice (SourceRefinement_MLDSAAdapter.observe out) 19] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_19 /states_19 /=.
qed.

(* CONTROL: LEAF_COORDINATE_19 *)
lemma leaf_19_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (19+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 19 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 19)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 19) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 19) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 19 SourceRefinement_MLDSAAdapter.leaf_index_19.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_19_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_19 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_19 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 19) 256 (SplitTree_MLDSAData.path 19)
    (states_19 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 19) 256
  (SplitTree_MLDSAData.path 19) (states_19 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_20 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20;
   slice (SourceRefinement_MLDSAAdapter.observe out) 20].

lemma path_shape_20 : SplitTree_MLDSAData.path 20 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,636927)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_20 /=. qed.

lemma states_first_20 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_20 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_20 /first_state /slice /=. qed.

lemma states_last_20 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_20 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 20.
proof. by rewrite /states_20 /final_state /=. qed.

lemma leaf_20_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 20) (states_20 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 1 5639874
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_2_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 20 5639874 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 5 0 5157610
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_5_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 20 20 5157610 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 10 0 636927
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_10_0.
have Efinal : edge_contract 8380417 2 1 20 20 636927
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 20 20 636927
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 20 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_20 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 20 20 636927 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 20).
have T7 := trace_cons_intro 8380417 1 (2,1,636927) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20) (slice (SourceRefinement_MLDSAAdapter.observe out) 20) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5157610) [(2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20) [slice (SourceRefinement_MLDSAAdapter.observe out) 20] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5639874) [(2,2,5157610); (2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 20] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,5639874); (2,2,5157610); (2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 20] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 20] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 20] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 20] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,636927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 20] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_20 /states_20 /=.
qed.

(* CONTROL: LEAF_COORDINATE_20 *)
lemma leaf_20_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (20+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 20 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 20)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 20) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 20) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 20 SourceRefinement_MLDSAAdapter.leaf_index_20.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_20_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_20 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_20 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 20) 256 (SplitTree_MLDSAData.path 20)
    (states_20 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 20) 256
  (SplitTree_MLDSAData.path 20) (states_20 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_21 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20;
   slice (SourceRefinement_MLDSAAdapter.observe out) 21].

lemma path_shape_21 : SplitTree_MLDSAData.path 21 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,7743490)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_21 /=. qed.

lemma states_first_21 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_21 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_21 /first_state /slice /=. qed.

lemma states_last_21 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_21 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 21.
proof. by rewrite /states_21 /final_state /=. qed.

lemma leaf_21_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 21) (states_21 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 1 5639874
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_2_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 20 5639874 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 5 0 5157610
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_5_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 20 20 5157610 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 10 1 7743490
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_10_1.
have Efinal : edge_contract 8380417 2 1 20 21 7743490
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 20 21 7743490
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 21 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_21 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 20 21 7743490 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 21).
have T7 := trace_cons_intro 8380417 1 (2,1,7743490) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20) (slice (SourceRefinement_MLDSAAdapter.observe out) 21) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5157610) [(2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20) [slice (SourceRefinement_MLDSAAdapter.observe out) 21] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5639874) [(2,2,5157610); (2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 21] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,5639874); (2,2,5157610); (2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 21] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 21] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 21] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 21] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,5157610); (2,1,7743490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 20; slice (SourceRefinement_MLDSAAdapter.observe out) 21] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_21 /states_21 /=.
qed.

(* CONTROL: LEAF_COORDINATE_21 *)
lemma leaf_21_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (21+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 21 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 21)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 21) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 21) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 21 SourceRefinement_MLDSAAdapter.leaf_index_21.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_21_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_21 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_21 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 21) 256 (SplitTree_MLDSAData.path 21)
    (states_21 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 21) 256
  (SplitTree_MLDSAData.path 21) (states_21 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_22 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22;
   slice (SourceRefinement_MLDSAAdapter.observe out) 22].

lemma path_shape_22 : SplitTree_MLDSAData.path 22 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,4415111)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_22 /=. qed.

lemma states_first_22 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_22 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_22 /first_state /slice /=. qed.

lemma states_last_22 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_22 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 22.
proof. by rewrite /states_22 /final_state /=. qed.

lemma leaf_22_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 22) (states_22 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 1 5639874
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_2_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 20 5639874 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 5 1 3222807
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_5_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 20 22 3222807 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 11 0 4415111
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_11_0.
have Efinal : edge_contract 8380417 2 1 22 22 4415111
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 22 22 4415111
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 22 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_22 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 22 22 4415111 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 22).
have T7 := trace_cons_intro 8380417 1 (2,1,4415111) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22) (slice (SourceRefinement_MLDSAAdapter.observe out) 22) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3222807) [(2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22) [slice (SourceRefinement_MLDSAAdapter.observe out) 22] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5639874) [(2,2,3222807); (2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 22] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,5639874); (2,2,3222807); (2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 22] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 22] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 22] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 22] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,4415111)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 22] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_22 /states_22 /=.
qed.

(* CONTROL: LEAF_COORDINATE_22 *)
lemma leaf_22_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (22+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 22 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 22)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 22) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 22) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 22 SourceRefinement_MLDSAAdapter.leaf_index_22.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_22_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_22 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_22 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 22) 256 (SplitTree_MLDSAData.path 22)
    (states_22 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 22) 256
  (SplitTree_MLDSAData.path 22) (states_22 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_23 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22;
   slice (SourceRefinement_MLDSAAdapter.observe out) 23].

lemma path_shape_23 : SplitTree_MLDSAData.path 23 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,3965306)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_23 /=. qed.

lemma states_first_23 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_23 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_23 /first_state /slice /=. qed.

lemma states_last_23 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_23 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 23.
proof. by rewrite /states_23 /final_state /=. qed.

lemma leaf_23_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 23) (states_23 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 0 4317364
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_1_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 16 4317364 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 2 1 5639874
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_2_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 16 20 5639874 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 5 1 3222807
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_5_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 20 22 3222807 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 11 1 3965306
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_11_1.
have Efinal : edge_contract 8380417 2 1 22 23 3965306
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 22 23 3965306
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 23 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_23 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 22 23 3965306 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 23).
have T7 := trace_cons_intro 8380417 1 (2,1,3965306) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22) (slice (SourceRefinement_MLDSAAdapter.observe out) 23) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3222807) [(2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22) [slice (SourceRefinement_MLDSAAdapter.observe out) 23] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5639874) [(2,2,3222807); (2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 23] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4317364) [(2,4,5639874); (2,2,3222807); (2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 23] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 23] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 23] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 23] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4317364); (2,4,5639874); (2,2,3222807); (2,1,3965306)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 20; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 22; slice (SourceRefinement_MLDSAAdapter.observe out) 23] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_23 /states_23 /=.
qed.

(* CONTROL: LEAF_COORDINATE_23 *)
lemma leaf_23_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (23+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 23 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 23)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 23) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 23) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 23 SourceRefinement_MLDSAAdapter.leaf_index_23.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_23_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_23 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_23 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 23) 256 (SplitTree_MLDSAData.path 23)
    (states_23 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 23) 256
  (SplitTree_MLDSAData.path 23) (states_23 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_24 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe out) 24].

lemma path_shape_24 : SplitTree_MLDSAData.path 24 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,4423672)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_24 /=. qed.

lemma states_first_24 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_24 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_24 /first_state /slice /=. qed.

lemma states_last_24 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_24 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 24.
proof. by rewrite /states_24 /final_state /=. qed.

lemma leaf_24_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 24) (states_24 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 0 4793971
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_3_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 24 4793971 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 6 0 5258977
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_6_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 24 24 5258977 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 12 0 4423672
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_12_0.
have Efinal : edge_contract 8380417 2 1 24 24 4423672
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 24 24 4423672
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 24 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_24 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 24 24 4423672 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 24).
have T7 := trace_cons_intro 8380417 1 (2,1,4423672) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24) (slice (SourceRefinement_MLDSAAdapter.observe out) 24) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5258977) [(2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24) [slice (SourceRefinement_MLDSAAdapter.observe out) 24] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4793971) [(2,2,5258977); (2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 24] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,4793971); (2,2,5258977); (2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 24] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 24] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 24] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 24] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,4423672)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 24] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_24 /states_24 /=.
qed.

(* CONTROL: LEAF_COORDINATE_24 *)
lemma leaf_24_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (24+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 24 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 24)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 24) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 24) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 24 SourceRefinement_MLDSAAdapter.leaf_index_24.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_24_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_24 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_24 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 24) 256 (SplitTree_MLDSAData.path 24)
    (states_24 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 24) 256
  (SplitTree_MLDSAData.path 24) (states_24 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_25 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe out) 25].

lemma path_shape_25 : SplitTree_MLDSAData.path 25 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,3956745)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_25 /=. qed.

lemma states_first_25 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_25 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_25 /first_state /slice /=. qed.

lemma states_last_25 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_25 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 25.
proof. by rewrite /states_25 /final_state /=. qed.

lemma leaf_25_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 25) (states_25 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 0 4793971
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_3_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 24 4793971 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 6 0 5258977
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_6_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 24 24 5258977 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 12 1 3956745
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_12_1.
have Efinal : edge_contract 8380417 2 1 24 25 3956745
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 24 25 3956745
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 25 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_25 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 24 25 3956745 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 25).
have T7 := trace_cons_intro 8380417 1 (2,1,3956745) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24) (slice (SourceRefinement_MLDSAAdapter.observe out) 25) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5258977) [(2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24) [slice (SourceRefinement_MLDSAAdapter.observe out) 25] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4793971) [(2,2,5258977); (2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 25] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,4793971); (2,2,5258977); (2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 25] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 25] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 25] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 25] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,5258977); (2,1,3956745)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 24; slice (SourceRefinement_MLDSAAdapter.observe out) 25] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_25 /states_25 /=.
qed.

(* CONTROL: LEAF_COORDINATE_25 *)
lemma leaf_25_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (25+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 25 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 25)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 25) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 25) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 25 SourceRefinement_MLDSAAdapter.leaf_index_25.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_25_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_25 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_25 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 25) 256 (SplitTree_MLDSAData.path 25)
    (states_25 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 25) 256
  (SplitTree_MLDSAData.path 25) (states_25 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_26 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26;
   slice (SourceRefinement_MLDSAAdapter.observe out) 26].

lemma path_shape_26 : SplitTree_MLDSAData.path 26 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,6084020)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_26 /=. qed.

lemma states_first_26 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_26 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_26 /first_state /slice /=. qed.

lemma states_last_26 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_26 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 26.
proof. by rewrite /states_26 /final_state /=. qed.

lemma leaf_26_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 26) (states_26 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 0 4793971
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_3_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 24 4793971 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 6 1 3121440
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_6_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 24 26 3121440 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 13 0 6084020
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_13_0.
have Efinal : edge_contract 8380417 2 1 26 26 6084020
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 26 26 6084020
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 26 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_26 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 26 26 6084020 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 26).
have T7 := trace_cons_intro 8380417 1 (2,1,6084020) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26) (slice (SourceRefinement_MLDSAAdapter.observe out) 26) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3121440) [(2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26) [slice (SourceRefinement_MLDSAAdapter.observe out) 26] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4793971) [(2,2,3121440); (2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 26] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,4793971); (2,2,3121440); (2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 26] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 26] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 26] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 26] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,6084020)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 26] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_26 /states_26 /=.
qed.

(* CONTROL: LEAF_COORDINATE_26 *)
lemma leaf_26_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (26+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 26 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 26)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 26) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 26) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 26 SourceRefinement_MLDSAAdapter.leaf_index_26.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_26_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_26 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_26 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 26) 256 (SplitTree_MLDSAData.path 26)
    (states_26 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 26) 256
  (SplitTree_MLDSAData.path 26) (states_26 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_27 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26;
   slice (SourceRefinement_MLDSAAdapter.observe out) 27].

lemma path_shape_27 : SplitTree_MLDSAData.path 27 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,2296397)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_27 /=. qed.

lemma states_first_27 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_27 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_27 /first_state /slice /=. qed.

lemma states_last_27 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_27 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 27.
proof. by rewrite /states_27 /final_state /=. qed.

lemma leaf_27_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 27) (states_27 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 0 4793971
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_3_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 24 4793971 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 6 1 3121440
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_6_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 24 26 3121440 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 13 1 2296397
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_13_1.
have Efinal : edge_contract 8380417 2 1 26 27 2296397
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 26 27 2296397
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 27 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_27 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 26 27 2296397 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 27).
have T7 := trace_cons_intro 8380417 1 (2,1,2296397) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26) (slice (SourceRefinement_MLDSAAdapter.observe out) 27) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3121440) [(2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26) [slice (SourceRefinement_MLDSAAdapter.observe out) 27] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4793971) [(2,2,3121440); (2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 27] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,4793971); (2,2,3121440); (2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 27] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 27] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 27] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 27] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,4793971); (2,2,3121440); (2,1,2296397)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 26; slice (SourceRefinement_MLDSAAdapter.observe out) 27] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_27 /states_27 /=.
qed.

(* CONTROL: LEAF_COORDINATE_27 *)
lemma leaf_27_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (27+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 27 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 27)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 27) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 27) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 27 SourceRefinement_MLDSAAdapter.leaf_index_27.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_27_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_27 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_27 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 27) 256 (SplitTree_MLDSAData.path 27)
    (states_27 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 27) 256
  (SplitTree_MLDSAData.path 27) (states_27 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_28 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28;
   slice (SourceRefinement_MLDSAAdapter.observe out) 28].

lemma path_shape_28 : SplitTree_MLDSAData.path 28 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,5095502)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_28 /=. qed.

lemma states_first_28 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_28 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_28 /first_state /slice /=. qed.

lemma states_last_28 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_28 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 28.
proof. by rewrite /states_28 /final_state /=. qed.

lemma leaf_28_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 28) (states_28 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 1 3586446
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_3_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 28 3586446 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 7 0 8106357
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_7_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 28 28 8106357 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 14 0 5095502
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_14_0.
have Efinal : edge_contract 8380417 2 1 28 28 5095502
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 28 28 5095502
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 28 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_28 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 28 28 5095502 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 28).
have T7 := trace_cons_intro 8380417 1 (2,1,5095502) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28) (slice (SourceRefinement_MLDSAAdapter.observe out) 28) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8106357) [(2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28) [slice (SourceRefinement_MLDSAAdapter.observe out) 28] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3586446) [(2,2,8106357); (2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 28] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,3586446); (2,2,8106357); (2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 28] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 28] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 28] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 28] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,5095502)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 28] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_28 /states_28 /=.
qed.

(* CONTROL: LEAF_COORDINATE_28 *)
lemma leaf_28_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (28+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 28 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 28)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 28) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 28) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 28 SourceRefinement_MLDSAAdapter.leaf_index_28.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_28_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_28 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_28 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 28) 256 (SplitTree_MLDSAData.path 28)
    (states_28 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 28) 256
  (SplitTree_MLDSAData.path 28) (states_28 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_29 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28;
   slice (SourceRefinement_MLDSAAdapter.observe out) 29].

lemma path_shape_29 : SplitTree_MLDSAData.path 29 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,3284915)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_29 /=. qed.

lemma states_first_29 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_29 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_29 /first_state /slice /=. qed.

lemma states_last_29 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_29 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 29.
proof. by rewrite /states_29 /final_state /=. qed.

lemma leaf_29_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 29) (states_29 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 1 3586446
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_3_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 28 3586446 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 7 0 8106357
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_7_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 28 28 8106357 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 14 1 3284915
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_14_1.
have Efinal : edge_contract 8380417 2 1 28 29 3284915
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 28 29 3284915
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 29 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_29 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 28 29 3284915 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 29).
have T7 := trace_cons_intro 8380417 1 (2,1,3284915) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28) (slice (SourceRefinement_MLDSAAdapter.observe out) 29) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8106357) [(2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28) [slice (SourceRefinement_MLDSAAdapter.observe out) 29] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3586446) [(2,2,8106357); (2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 29] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,3586446); (2,2,8106357); (2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 29] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 29] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 29] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 29] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,8106357); (2,1,3284915)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 28; slice (SourceRefinement_MLDSAAdapter.observe out) 29] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_29 /states_29 /=.
qed.

(* CONTROL: LEAF_COORDINATE_29 *)
lemma leaf_29_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (29+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 29 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 29)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 29) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 29) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 29 SourceRefinement_MLDSAAdapter.leaf_index_29.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_29_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_29 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_29 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 29) 256 (SplitTree_MLDSAData.path 29)
    (states_29 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 29) 256
  (SplitTree_MLDSAData.path 29) (states_29 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_30 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30;
   slice (SourceRefinement_MLDSAAdapter.observe out) 30].

lemma path_shape_30 : SplitTree_MLDSAData.path 30 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,4663471)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_30 /=. qed.

lemma states_first_30 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_30 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_30 /first_state /slice /=. qed.

lemma states_last_30 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_30 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 30.
proof. by rewrite /states_30 /final_state /=. qed.

lemma leaf_30_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 30) (states_30 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 1 3586446
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_3_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 28 3586446 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 7 1 274060
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_7_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 28 30 274060 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 15 0 4663471
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_15_0.
have Efinal : edge_contract 8380417 2 1 30 30 4663471
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 30 30 4663471
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 30 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_30 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 30 30 4663471 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 30).
have T7 := trace_cons_intro 8380417 1 (2,1,4663471) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30) (slice (SourceRefinement_MLDSAAdapter.observe out) 30) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,274060) [(2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30) [slice (SourceRefinement_MLDSAAdapter.observe out) 30] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3586446) [(2,2,274060); (2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 30] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,3586446); (2,2,274060); (2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 30] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 30] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 30] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 30] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,4663471)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 30] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_30 /states_30 /=.
qed.

(* CONTROL: LEAF_COORDINATE_30 *)
lemma leaf_30_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (30+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 30 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 30)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 30) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 30) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 30 SourceRefinement_MLDSAAdapter.leaf_index_30.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_30_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_30 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_30 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 30) 256 (SplitTree_MLDSAData.path 30)
    (states_30 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 30) 256
  (SplitTree_MLDSAData.path 30) (states_30 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_31 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30;
   slice (SourceRefinement_MLDSAAdapter.observe out) 31].

lemma path_shape_31 : SplitTree_MLDSAData.path 31 = [(2,128,4808194); (2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,3716946)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_31 /=. qed.

lemma states_first_31 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_31 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_31 /first_state /slice /=. qed.

lemma states_last_31 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_31 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 31.
proof. by rewrite /states_31 /final_state /=. qed.

lemma leaf_31_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 31) (states_31 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 0 3765607
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_0_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 0 3765607 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 0 5178923
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_0_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 0 5178923 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 0 1 601683
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_0_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 0 16 601683 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 1 1 4063053
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_1_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 16 24 4063053 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 3 1 3586446
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_3_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 24 28 3586446 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 7 1 274060
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_7_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 28 30 274060 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 15 1 3716946
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_15_1.
have Efinal : edge_contract 8380417 2 1 30 31 3716946
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 30 31 3716946
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 31 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_31 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 30 31 3716946 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 31).
have T7 := trace_cons_intro 8380417 1 (2,1,3716946) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30) (slice (SourceRefinement_MLDSAAdapter.observe out) 31) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,274060) [(2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30) [slice (SourceRefinement_MLDSAAdapter.observe out) 31] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3586446) [(2,2,274060); (2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 31] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4063053) [(2,4,3586446); (2,2,274060); (2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 31] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,601683) [(2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 31] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178923) [(2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 31] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 31] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,5178923); (2,16,601683); (2,8,4063053); (2,4,3586446); (2,2,274060); (2,1,3716946)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 16; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 24; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 28; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 30; slice (SourceRefinement_MLDSAAdapter.observe out) 31] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_31 /states_31 /=.
qed.

(* CONTROL: LEAF_COORDINATE_31 *)
lemma leaf_31_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (31+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 31 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 31)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 31) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 31) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 31 SourceRefinement_MLDSAAdapter.leaf_index_31.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_31_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_31 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_31 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 31) 256 (SplitTree_MLDSAData.path 31)
    (states_31 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 31) 256
  (SplitTree_MLDSAData.path 31) (states_31 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_0_32_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 0<=k<32 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=0) => E0.
+ rewrite E0 /=; exact (leaf_0_refinement ap out trace Hrelation).
case (k=1) => E1.
+ rewrite E1 /=; exact (leaf_1_refinement ap out trace Hrelation).
case (k=2) => E2.
+ rewrite E2 /=; exact (leaf_2_refinement ap out trace Hrelation).
case (k=3) => E3.
+ rewrite E3 /=; exact (leaf_3_refinement ap out trace Hrelation).
case (k=4) => E4.
+ rewrite E4 /=; exact (leaf_4_refinement ap out trace Hrelation).
case (k=5) => E5.
+ rewrite E5 /=; exact (leaf_5_refinement ap out trace Hrelation).
case (k=6) => E6.
+ rewrite E6 /=; exact (leaf_6_refinement ap out trace Hrelation).
case (k=7) => E7.
+ rewrite E7 /=; exact (leaf_7_refinement ap out trace Hrelation).
case (k=8) => E8.
+ rewrite E8 /=; exact (leaf_8_refinement ap out trace Hrelation).
case (k=9) => E9.
+ rewrite E9 /=; exact (leaf_9_refinement ap out trace Hrelation).
case (k=10) => E10.
+ rewrite E10 /=; exact (leaf_10_refinement ap out trace Hrelation).
case (k=11) => E11.
+ rewrite E11 /=; exact (leaf_11_refinement ap out trace Hrelation).
case (k=12) => E12.
+ rewrite E12 /=; exact (leaf_12_refinement ap out trace Hrelation).
case (k=13) => E13.
+ rewrite E13 /=; exact (leaf_13_refinement ap out trace Hrelation).
case (k=14) => E14.
+ rewrite E14 /=; exact (leaf_14_refinement ap out trace Hrelation).
case (k=15) => E15.
+ rewrite E15 /=; exact (leaf_15_refinement ap out trace Hrelation).
case (k=16) => E16.
+ rewrite E16 /=; exact (leaf_16_refinement ap out trace Hrelation).
case (k=17) => E17.
+ rewrite E17 /=; exact (leaf_17_refinement ap out trace Hrelation).
case (k=18) => E18.
+ rewrite E18 /=; exact (leaf_18_refinement ap out trace Hrelation).
case (k=19) => E19.
+ rewrite E19 /=; exact (leaf_19_refinement ap out trace Hrelation).
case (k=20) => E20.
+ rewrite E20 /=; exact (leaf_20_refinement ap out trace Hrelation).
case (k=21) => E21.
+ rewrite E21 /=; exact (leaf_21_refinement ap out trace Hrelation).
case (k=22) => E22.
+ rewrite E22 /=; exact (leaf_22_refinement ap out trace Hrelation).
case (k=23) => E23.
+ rewrite E23 /=; exact (leaf_23_refinement ap out trace Hrelation).
case (k=24) => E24.
+ rewrite E24 /=; exact (leaf_24_refinement ap out trace Hrelation).
case (k=25) => E25.
+ rewrite E25 /=; exact (leaf_25_refinement ap out trace Hrelation).
case (k=26) => E26.
+ rewrite E26 /=; exact (leaf_26_refinement ap out trace Hrelation).
case (k=27) => E27.
+ rewrite E27 /=; exact (leaf_27_refinement ap out trace Hrelation).
case (k=28) => E28.
+ rewrite E28 /=; exact (leaf_28_refinement ap out trace Hrelation).
case (k=29) => E29.
+ rewrite E29 /=; exact (leaf_29_refinement ap out trace Hrelation).
case (k=30) => E30.
+ rewrite E30 /=; exact (leaf_30_refinement ap out trace Hrelation).
have -> : k=31 by smt().
rewrite /=; exact (leaf_31_refinement ap out trace Hrelation).
qed.
