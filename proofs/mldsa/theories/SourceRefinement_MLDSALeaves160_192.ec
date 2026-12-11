require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_160 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe out) 160].

lemma path_shape_160 : SplitTree_MLDSAData.path 160 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,5346675)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_160 /=. qed.

lemma states_first_160 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_160 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_160 /first_state /slice /=. qed.

lemma states_last_160 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_160 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 160.
proof. by rewrite /states_160 /final_state /=. qed.

lemma leaf_160_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 160) (states_160 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 0 3756790
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_20_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 160 3756790 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 40 0 7062739
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_40 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_40_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 160 160 7062739 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 80 0 5346675
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_80 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_80_0.
have Efinal : edge_contract 8380417 2 1 160 160 5346675
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 160 160 5346675
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 160 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_160 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 160 160 5346675 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 160).
have T7 := trace_cons_intro 8380417 1 (2,1,5346675) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160) (slice (SourceRefinement_MLDSAAdapter.observe out) 160) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7062739) [(2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160) [slice (SourceRefinement_MLDSAAdapter.observe out) 160] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3756790) [(2,2,7062739); (2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 160] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,3756790); (2,2,7062739); (2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 160] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 160] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 160] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 160] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,5346675)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 160] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_160 /states_160 /=.
qed.

(* CONTROL: LEAF_COORDINATE_160 *)
lemma leaf_160_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (160+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 160 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 160)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 160) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 160) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 160 SourceRefinement_MLDSAAdapter.leaf_index_160.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_160_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_160 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_160 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 160) 256 (SplitTree_MLDSAData.path 160)
    (states_160 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 160) 256
  (SplitTree_MLDSAData.path 160) (states_160 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_161 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe out) 161].

lemma path_shape_161 : SplitTree_MLDSAData.path 161 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,3033742)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_161 /=. qed.

lemma states_first_161 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_161 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_161 /first_state /slice /=. qed.

lemma states_last_161 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_161 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 161.
proof. by rewrite /states_161 /final_state /=. qed.

lemma leaf_161_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 161) (states_161 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 0 3756790
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_20_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 160 3756790 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 40 0 7062739
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_40 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_40_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 160 160 7062739 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 80 1 3033742
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_80 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_80_1.
have Efinal : edge_contract 8380417 2 1 160 161 3033742
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 160 161 3033742
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 161 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_161 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 160 161 3033742 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 161).
have T7 := trace_cons_intro 8380417 1 (2,1,3033742) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160) (slice (SourceRefinement_MLDSAAdapter.observe out) 161) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7062739) [(2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160) [slice (SourceRefinement_MLDSAAdapter.observe out) 161] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3756790) [(2,2,7062739); (2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 161] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,3756790); (2,2,7062739); (2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 161] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 161] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 161] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 161] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,7062739); (2,1,3033742)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 160; slice (SourceRefinement_MLDSAAdapter.observe out) 161] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_161 /states_161 /=.
qed.

(* CONTROL: LEAF_COORDINATE_161 *)
lemma leaf_161_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (161+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 161 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 161)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 161) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 161) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 161 SourceRefinement_MLDSAAdapter.leaf_index_161.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_161_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_161 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_161 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 161) 256 (SplitTree_MLDSAData.path 161)
    (states_161 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 161) 256
  (SplitTree_MLDSAData.path 161) (states_161 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_162 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162;
   slice (SourceRefinement_MLDSAAdapter.observe out) 162].

lemma path_shape_162 : SplitTree_MLDSAData.path 162 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,8041997)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_162 /=. qed.

lemma states_first_162 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_162 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_162 /first_state /slice /=. qed.

lemma states_last_162 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_162 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 162.
proof. by rewrite /states_162 /final_state /=. qed.

lemma leaf_162_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 162) (states_162 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 0 3756790
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_20_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 160 3756790 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 40 1 1317678
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_40 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_40_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 160 162 1317678 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 81 0 8041997
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_81 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_81_0.
have Efinal : edge_contract 8380417 2 1 162 162 8041997
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 162 162 8041997
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 162 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_162 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 162 162 8041997 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 162).
have T7 := trace_cons_intro 8380417 1 (2,1,8041997) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162) (slice (SourceRefinement_MLDSAAdapter.observe out) 162) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1317678) [(2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162) [slice (SourceRefinement_MLDSAAdapter.observe out) 162] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3756790) [(2,2,1317678); (2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 162] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,3756790); (2,2,1317678); (2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 162] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 162] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 162] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 162] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,8041997)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 162] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_162 /states_162 /=.
qed.

(* CONTROL: LEAF_COORDINATE_162 *)
lemma leaf_162_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (162+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 162 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 162)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 162) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 162) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 162 SourceRefinement_MLDSAAdapter.leaf_index_162.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_162_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_162 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_162 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 162) 256 (SplitTree_MLDSAData.path 162)
    (states_162 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 162) 256
  (SplitTree_MLDSAData.path 162) (states_162 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_163 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162;
   slice (SourceRefinement_MLDSAAdapter.observe out) 163].

lemma path_shape_163 : SplitTree_MLDSAData.path 163 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,338420)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_163 /=. qed.

lemma states_first_163 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_163 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_163 /first_state /slice /=. qed.

lemma states_last_163 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_163 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 163.
proof. by rewrite /states_163 /final_state /=. qed.

lemma leaf_163_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 163) (states_163 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 0 3756790
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_20_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 160 3756790 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 40 1 1317678
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_40 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_40_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 160 162 1317678 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 81 1 338420
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_81 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_81_1.
have Efinal : edge_contract 8380417 2 1 162 163 338420
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 162 163 338420
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 163 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_163 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 162 163 338420 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 163).
have T7 := trace_cons_intro 8380417 1 (2,1,338420) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162) (slice (SourceRefinement_MLDSAAdapter.observe out) 163) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1317678) [(2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162) [slice (SourceRefinement_MLDSAAdapter.observe out) 163] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3756790) [(2,2,1317678); (2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 163] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,3756790); (2,2,1317678); (2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 163] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 163] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 163] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 163] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,3756790); (2,2,1317678); (2,1,338420)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 162; slice (SourceRefinement_MLDSAAdapter.observe out) 163] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_163 /states_163 /=.
qed.

(* CONTROL: LEAF_COORDINATE_163 *)
lemma leaf_163_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (163+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 163 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 163)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 163) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 163) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 163 SourceRefinement_MLDSAAdapter.leaf_index_163.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_163_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_163 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_163 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 163) 256 (SplitTree_MLDSAData.path 163)
    (states_163 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 163) 256
  (SplitTree_MLDSAData.path 163) (states_163 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_164 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164;
   slice (SourceRefinement_MLDSAAdapter.observe out) 164].

lemma path_shape_164 : SplitTree_MLDSAData.path 164 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,2647994)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_164 /=. qed.

lemma states_first_164 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_164 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_164 /first_state /slice /=. qed.

lemma states_last_164 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_164 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 164.
proof. by rewrite /states_164 /final_state /=. qed.

lemma leaf_164_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 164) (states_164 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 1 4623627
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_20_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 164 4623627 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 41 0 2461387
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_41 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_41_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 164 164 2461387 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 82 0 2647994
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_82 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_82_0.
have Efinal : edge_contract 8380417 2 1 164 164 2647994
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 164 164 2647994
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 164 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_164 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 164 164 2647994 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 164).
have T7 := trace_cons_intro 8380417 1 (2,1,2647994) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164) (slice (SourceRefinement_MLDSAAdapter.observe out) 164) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2461387) [(2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164) [slice (SourceRefinement_MLDSAAdapter.observe out) 164] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4623627) [(2,2,2461387); (2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 164] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,4623627); (2,2,2461387); (2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 164] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 164] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 164] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 164] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,2647994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 164] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_164 /states_164 /=.
qed.

(* CONTROL: LEAF_COORDINATE_164 *)
lemma leaf_164_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (164+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 164 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 164)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 164) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 164) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 164 SourceRefinement_MLDSAAdapter.leaf_index_164.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_164_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_164 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_164 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 164) 256 (SplitTree_MLDSAData.path 164)
    (states_164 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 164) 256
  (SplitTree_MLDSAData.path 164) (states_164 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_165 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164;
   slice (SourceRefinement_MLDSAAdapter.observe out) 165].

lemma path_shape_165 : SplitTree_MLDSAData.path 165 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,5732423)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_165 /=. qed.

lemma states_first_165 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_165 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_165 /first_state /slice /=. qed.

lemma states_last_165 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_165 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 165.
proof. by rewrite /states_165 /final_state /=. qed.

lemma leaf_165_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 165) (states_165 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 1 4623627
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_20_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 164 4623627 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 41 0 2461387
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_41 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_41_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 164 164 2461387 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 82 1 5732423
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_82 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_82_1.
have Efinal : edge_contract 8380417 2 1 164 165 5732423
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 164 165 5732423
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 165 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_165 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 164 165 5732423 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 165).
have T7 := trace_cons_intro 8380417 1 (2,1,5732423) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164) (slice (SourceRefinement_MLDSAAdapter.observe out) 165) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2461387) [(2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164) [slice (SourceRefinement_MLDSAAdapter.observe out) 165] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4623627) [(2,2,2461387); (2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 165] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,4623627); (2,2,2461387); (2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 165] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 165] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 165] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 165] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,2461387); (2,1,5732423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 164; slice (SourceRefinement_MLDSAAdapter.observe out) 165] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_165 /states_165 /=.
qed.

(* CONTROL: LEAF_COORDINATE_165 *)
lemma leaf_165_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (165+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 165 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 165)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 165) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 165) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 165 SourceRefinement_MLDSAAdapter.leaf_index_165.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_165_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_165 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_165 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 165) 256 (SplitTree_MLDSAData.path 165)
    (states_165 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 165) 256
  (SplitTree_MLDSAData.path 165) (states_165 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_166 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166;
   slice (SourceRefinement_MLDSAAdapter.observe out) 166].

lemma path_shape_166 : SplitTree_MLDSAData.path 166 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,3009748)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_166 /=. qed.

lemma states_first_166 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_166 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_166 /first_state /slice /=. qed.

lemma states_last_166 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_166 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 166.
proof. by rewrite /states_166 /final_state /=. qed.

lemma leaf_166_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 166) (states_166 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 1 4623627
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_20_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 164 4623627 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 41 1 5919030
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_41 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_41_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 164 166 5919030 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 83 0 3009748
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_83 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_83_0.
have Efinal : edge_contract 8380417 2 1 166 166 3009748
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 166 166 3009748
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 166 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_166 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 166 166 3009748 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 166).
have T7 := trace_cons_intro 8380417 1 (2,1,3009748) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166) (slice (SourceRefinement_MLDSAAdapter.observe out) 166) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5919030) [(2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166) [slice (SourceRefinement_MLDSAAdapter.observe out) 166] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4623627) [(2,2,5919030); (2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 166] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,4623627); (2,2,5919030); (2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 166] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 166] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 166] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 166] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,3009748)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 166] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_166 /states_166 /=.
qed.

(* CONTROL: LEAF_COORDINATE_166 *)
lemma leaf_166_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (166+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 166 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 166)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 166) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 166) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 166 SourceRefinement_MLDSAAdapter.leaf_index_166.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_166_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_166 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_166 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 166) 256 (SplitTree_MLDSAData.path 166)
    (states_166 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 166) 256
  (SplitTree_MLDSAData.path 166) (states_166 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_167 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166;
   slice (SourceRefinement_MLDSAAdapter.observe out) 167].

lemma path_shape_167 : SplitTree_MLDSAData.path 167 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,5370669)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_167 /=. qed.

lemma states_first_167 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_167 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_167 /first_state /slice /=. qed.

lemma states_last_167 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_167 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 167.
proof. by rewrite /states_167 /final_state /=. qed.

lemma leaf_167_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 167) (states_167 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 0 2453983
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_10_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 160 2453983 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 20 1 4623627
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_20_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 160 164 4623627 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 41 1 5919030
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_41 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_41_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 164 166 5919030 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 83 1 5370669
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_83 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_83_1.
have Efinal : edge_contract 8380417 2 1 166 167 5370669
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 166 167 5370669
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 167 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_167 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 166 167 5370669 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 167).
have T7 := trace_cons_intro 8380417 1 (2,1,5370669) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166) (slice (SourceRefinement_MLDSAAdapter.observe out) 167) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5919030) [(2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166) [slice (SourceRefinement_MLDSAAdapter.observe out) 167] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4623627) [(2,2,5919030); (2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 167] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2453983) [(2,4,4623627); (2,2,5919030); (2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 167] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 167] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 167] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 167] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,2453983); (2,4,4623627); (2,2,5919030); (2,1,5370669)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 164; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 166; slice (SourceRefinement_MLDSAAdapter.observe out) 167] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_167 /states_167 /=.
qed.

(* CONTROL: LEAF_COORDINATE_167 *)
lemma leaf_167_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (167+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 167 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 167)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 167) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 167) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 167 SourceRefinement_MLDSAAdapter.leaf_index_167.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_167_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_167 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_167 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 167) 256 (SplitTree_MLDSAData.path 167)
    (states_167 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 167) 256
  (SplitTree_MLDSAData.path 167) (states_167 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_168 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe out) 168].

lemma path_shape_168 : SplitTree_MLDSAData.path 168 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,5767564)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_168 /=. qed.

lemma states_first_168 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_168 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_168 /first_state /slice /=. qed.

lemma states_last_168 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_168 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 168.
proof. by rewrite /states_168 /final_state /=. qed.

lemma leaf_168_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 168) (states_168 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 0 6444618
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_21_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 168 6444618 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 42 0 3035980
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_42 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_42_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 168 168 3035980 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 84 0 5767564
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_84 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_84_0.
have Efinal : edge_contract 8380417 2 1 168 168 5767564
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 168 168 5767564
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 168 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_168 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 168 168 5767564 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 168).
have T7 := trace_cons_intro 8380417 1 (2,1,5767564) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168) (slice (SourceRefinement_MLDSAAdapter.observe out) 168) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3035980) [(2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168) [slice (SourceRefinement_MLDSAAdapter.observe out) 168] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6444618) [(2,2,3035980); (2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 168] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,6444618); (2,2,3035980); (2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 168] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 168] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 168] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 168] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,5767564)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 168] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_168 /states_168 /=.
qed.

(* CONTROL: LEAF_COORDINATE_168 *)
lemma leaf_168_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (168+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 168 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 168)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 168) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 168) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 168 SourceRefinement_MLDSAAdapter.leaf_index_168.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_168_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_168 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_168 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 168) 256 (SplitTree_MLDSAData.path 168)
    (states_168 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 168) 256
  (SplitTree_MLDSAData.path 168) (states_168 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_169 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe out) 169].

lemma path_shape_169 : SplitTree_MLDSAData.path 169 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,2612853)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_169 /=. qed.

lemma states_first_169 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_169 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_169 /first_state /slice /=. qed.

lemma states_last_169 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_169 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 169.
proof. by rewrite /states_169 /final_state /=. qed.

lemma leaf_169_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 169) (states_169 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 0 6444618
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_21_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 168 6444618 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 42 0 3035980
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_42 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_42_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 168 168 3035980 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 84 1 2612853
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_84 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_84_1.
have Efinal : edge_contract 8380417 2 1 168 169 2612853
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 168 169 2612853
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 169 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_169 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 168 169 2612853 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 169).
have T7 := trace_cons_intro 8380417 1 (2,1,2612853) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168) (slice (SourceRefinement_MLDSAAdapter.observe out) 169) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3035980) [(2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168) [slice (SourceRefinement_MLDSAAdapter.observe out) 169] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6444618) [(2,2,3035980); (2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 169] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,6444618); (2,2,3035980); (2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 169] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 169] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 169] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 169] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,3035980); (2,1,2612853)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 168; slice (SourceRefinement_MLDSAAdapter.observe out) 169] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_169 /states_169 /=.
qed.

(* CONTROL: LEAF_COORDINATE_169 *)
lemma leaf_169_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (169+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 169 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 169)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 169) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 169) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 169 SourceRefinement_MLDSAAdapter.leaf_index_169.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_169_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_169 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_169 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 169) 256 (SplitTree_MLDSAData.path 169)
    (states_169 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 169) 256
  (SplitTree_MLDSAData.path 169) (states_169 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_170 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170;
   slice (SourceRefinement_MLDSAAdapter.observe out) 170].

lemma path_shape_170 : SplitTree_MLDSAData.path 170 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4148469)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_170 /=. qed.

lemma states_first_170 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_170 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_170 /first_state /slice /=. qed.

lemma states_last_170 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_170 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 170.
proof. by rewrite /states_170 /final_state /=. qed.

lemma leaf_170_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 170) (states_170 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 0 6444618
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_21_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 168 6444618 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 42 1 5344437
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_42 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_42_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 168 170 5344437 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 85 0 4148469
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_85 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_85_0.
have Efinal : edge_contract 8380417 2 1 170 170 4148469
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 170 170 4148469
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 170 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_170 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 170 170 4148469 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 170).
have T7 := trace_cons_intro 8380417 1 (2,1,4148469) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170) (slice (SourceRefinement_MLDSAAdapter.observe out) 170) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5344437) [(2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170) [slice (SourceRefinement_MLDSAAdapter.observe out) 170] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6444618) [(2,2,5344437); (2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 170] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,6444618); (2,2,5344437); (2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 170] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 170] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 170] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 170] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4148469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 170] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_170 /states_170 /=.
qed.

(* CONTROL: LEAF_COORDINATE_170 *)
lemma leaf_170_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (170+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 170 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 170)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 170) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 170) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 170 SourceRefinement_MLDSAAdapter.leaf_index_170.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_170_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_170 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_170 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 170) 256 (SplitTree_MLDSAData.path 170)
    (states_170 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 170) 256
  (SplitTree_MLDSAData.path 170) (states_170 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_171 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170;
   slice (SourceRefinement_MLDSAAdapter.observe out) 171].

lemma path_shape_171 : SplitTree_MLDSAData.path 171 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4231948)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_171 /=. qed.

lemma states_first_171 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_171 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_171 /first_state /slice /=. qed.

lemma states_last_171 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_171 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 171.
proof. by rewrite /states_171 /final_state /=. qed.

lemma leaf_171_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 171) (states_171 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 0 6444618
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_21_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 168 6444618 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 42 1 5344437
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_42 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_42_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 168 170 5344437 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 85 1 4231948
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_85 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_85_1.
have Efinal : edge_contract 8380417 2 1 170 171 4231948
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 170 171 4231948
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 171 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_171 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 170 171 4231948 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 171).
have T7 := trace_cons_intro 8380417 1 (2,1,4231948) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170) (slice (SourceRefinement_MLDSAAdapter.observe out) 171) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5344437) [(2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170) [slice (SourceRefinement_MLDSAAdapter.observe out) 171] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6444618) [(2,2,5344437); (2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 171] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,6444618); (2,2,5344437); (2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 171] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 171] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 171] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 171] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,6444618); (2,2,5344437); (2,1,4231948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 170; slice (SourceRefinement_MLDSAAdapter.observe out) 171] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_171 /states_171 /=.
qed.

(* CONTROL: LEAF_COORDINATE_171 *)
lemma leaf_171_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (171+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 171 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 171)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 171) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 171) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 171 SourceRefinement_MLDSAAdapter.leaf_index_171.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_171_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_171 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_171 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 171) 256 (SplitTree_MLDSAData.path 171)
    (states_171 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 171) 256
  (SplitTree_MLDSAData.path 171) (states_171 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_172 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172;
   slice (SourceRefinement_MLDSAAdapter.observe out) 172].

lemma path_shape_172 : SplitTree_MLDSAData.path 172 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,749577)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_172 /=. qed.

lemma states_first_172 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_172 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_172 /first_state /slice /=. qed.

lemma states_last_172 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_172 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 172.
proof. by rewrite /states_172 /final_state /=. qed.

lemma leaf_172_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 172) (states_172 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 1 1935799
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_21_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 172 1935799 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 43 0 621164
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_43 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_43_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 172 172 621164 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 86 0 749577
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_86 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_86_0.
have Efinal : edge_contract 8380417 2 1 172 172 749577
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 172 172 749577
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 172 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_172 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 172 172 749577 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 172).
have T7 := trace_cons_intro 8380417 1 (2,1,749577) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172) (slice (SourceRefinement_MLDSAAdapter.observe out) 172) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,621164) [(2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172) [slice (SourceRefinement_MLDSAAdapter.observe out) 172] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1935799) [(2,2,621164); (2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 172] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,1935799); (2,2,621164); (2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 172] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 172] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 172] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 172] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,749577)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 172] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_172 /states_172 /=.
qed.

(* CONTROL: LEAF_COORDINATE_172 *)
lemma leaf_172_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (172+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 172 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 172)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 172) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 172) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 172 SourceRefinement_MLDSAAdapter.leaf_index_172.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_172_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_172 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_172 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 172) 256 (SplitTree_MLDSAData.path 172)
    (states_172 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 172) 256
  (SplitTree_MLDSAData.path 172) (states_172 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_173 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172;
   slice (SourceRefinement_MLDSAAdapter.observe out) 173].

lemma path_shape_173 : SplitTree_MLDSAData.path 173 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,7630840)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_173 /=. qed.

lemma states_first_173 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_173 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_173 /first_state /slice /=. qed.

lemma states_last_173 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_173 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 173.
proof. by rewrite /states_173 /final_state /=. qed.

lemma leaf_173_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 173) (states_173 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 1 1935799
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_21_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 172 1935799 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 43 0 621164
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_43 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_43_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 172 172 621164 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 86 1 7630840
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_86 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_86_1.
have Efinal : edge_contract 8380417 2 1 172 173 7630840
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 172 173 7630840
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 173 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_173 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 172 173 7630840 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 173).
have T7 := trace_cons_intro 8380417 1 (2,1,7630840) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172) (slice (SourceRefinement_MLDSAAdapter.observe out) 173) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,621164) [(2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172) [slice (SourceRefinement_MLDSAAdapter.observe out) 173] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1935799) [(2,2,621164); (2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 173] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,1935799); (2,2,621164); (2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 173] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 173] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 173] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 173] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,621164); (2,1,7630840)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 172; slice (SourceRefinement_MLDSAAdapter.observe out) 173] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_173 /states_173 /=.
qed.

(* CONTROL: LEAF_COORDINATE_173 *)
lemma leaf_173_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (173+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 173 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 173)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 173) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 173) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 173 SourceRefinement_MLDSAAdapter.leaf_index_173.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_173_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_173 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_173 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 173) 256 (SplitTree_MLDSAData.path 173)
    (states_173 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 173) 256
  (SplitTree_MLDSAData.path 173) (states_173 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_174 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174;
   slice (SourceRefinement_MLDSAAdapter.observe out) 174].

lemma path_shape_174 : SplitTree_MLDSAData.path 174 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4357667)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_174 /=. qed.

lemma states_first_174 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_174 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_174 /first_state /slice /=. qed.

lemma states_last_174 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_174 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 174.
proof. by rewrite /states_174 /final_state /=. qed.

lemma leaf_174_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 174) (states_174 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 1 1935799
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_21_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 172 1935799 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 43 1 7759253
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_43 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_43_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 172 174 7759253 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 87 0 4357667
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_87 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_87_0.
have Efinal : edge_contract 8380417 2 1 174 174 4357667
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 174 174 4357667
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 174 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_174 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 174 174 4357667 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 174).
have T7 := trace_cons_intro 8380417 1 (2,1,4357667) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174) (slice (SourceRefinement_MLDSAAdapter.observe out) 174) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7759253) [(2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174) [slice (SourceRefinement_MLDSAAdapter.observe out) 174] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1935799) [(2,2,7759253); (2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 174] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,1935799); (2,2,7759253); (2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 174] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 174] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 174] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 174] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4357667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 174] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_174 /states_174 /=.
qed.

(* CONTROL: LEAF_COORDINATE_174 *)
lemma leaf_174_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (174+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 174 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 174)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 174) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 174) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 174 SourceRefinement_MLDSAAdapter.leaf_index_174.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_174_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_174 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_174 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 174) 256 (SplitTree_MLDSAData.path 174)
    (states_174 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 174) 256
  (SplitTree_MLDSAData.path 174) (states_174 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_175 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174;
   slice (SourceRefinement_MLDSAAdapter.observe out) 175].

lemma path_shape_175 : SplitTree_MLDSAData.path 175 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4022750)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_175 /=. qed.

lemma states_first_175 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_175 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_175 /first_state /slice /=. qed.

lemma states_last_175 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_175 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 175.
proof. by rewrite /states_175 /final_state /=. qed.

lemma leaf_175_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 175) (states_175 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 0 7375178
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_5_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 160 7375178 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 10 1 5926434
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_10_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 160 168 5926434 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 21 1 1935799
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_21_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 168 172 1935799 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 43 1 7759253
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_43 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_43_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 172 174 7759253 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 87 1 4022750
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_87 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_87_1.
have Efinal : edge_contract 8380417 2 1 174 175 4022750
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 174 175 4022750
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 175 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_175 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 174 175 4022750 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 175).
have T7 := trace_cons_intro 8380417 1 (2,1,4022750) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174) (slice (SourceRefinement_MLDSAAdapter.observe out) 175) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7759253) [(2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174) [slice (SourceRefinement_MLDSAAdapter.observe out) 175] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1935799) [(2,2,7759253); (2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 175] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5926434) [(2,4,1935799); (2,2,7759253); (2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 175] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7375178) [(2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 175] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 175] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 175] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,7375178); (2,8,5926434); (2,4,1935799); (2,2,7759253); (2,1,4022750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 168; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 172; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 174; slice (SourceRefinement_MLDSAAdapter.observe out) 175] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_175 /states_175 /=.
qed.

(* CONTROL: LEAF_COORDINATE_175 *)
lemma leaf_175_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (175+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 175 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 175)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 175) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 175) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 175 SourceRefinement_MLDSAAdapter.leaf_index_175.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_175_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_175 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_175 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 175) 256 (SplitTree_MLDSAData.path 175)
    (states_175 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 175) 256
  (SplitTree_MLDSAData.path 175) (states_175 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_176 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe out) 176].

lemma path_shape_176 : SplitTree_MLDSAData.path 176 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,3980599)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_176 /=. qed.

lemma states_first_176 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_176 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_176 /first_state /slice /=. qed.

lemma states_last_176 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_176 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 176.
proof. by rewrite /states_176 /final_state /=. qed.

lemma leaf_176_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 176) (states_176 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 0 6663429
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_22_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 176 6663429 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 44 0 3901472
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_44 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_44_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 176 176 3901472 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 88 0 3980599
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_88 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_88_0.
have Efinal : edge_contract 8380417 2 1 176 176 3980599
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 176 176 3980599
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 176 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_176 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 176 176 3980599 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 176).
have T7 := trace_cons_intro 8380417 1 (2,1,3980599) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176) (slice (SourceRefinement_MLDSAAdapter.observe out) 176) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3901472) [(2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176) [slice (SourceRefinement_MLDSAAdapter.observe out) 176] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6663429) [(2,2,3901472); (2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 176] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,6663429); (2,2,3901472); (2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 176] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 176] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 176] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 176] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,3980599)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 176] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_176 /states_176 /=.
qed.

(* CONTROL: LEAF_COORDINATE_176 *)
lemma leaf_176_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (176+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 176 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 176)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 176) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 176) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 176 SourceRefinement_MLDSAAdapter.leaf_index_176.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_176_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_176 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_176 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 176) 256 (SplitTree_MLDSAData.path 176)
    (states_176 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 176) 256
  (SplitTree_MLDSAData.path 176) (states_176 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_177 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe out) 177].

lemma path_shape_177 : SplitTree_MLDSAData.path 177 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,4399818)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_177 /=. qed.

lemma states_first_177 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_177 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_177 /first_state /slice /=. qed.

lemma states_last_177 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_177 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 177.
proof. by rewrite /states_177 /final_state /=. qed.

lemma leaf_177_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 177) (states_177 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 0 6663429
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_22_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 176 6663429 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 44 0 3901472
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_44 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_44_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 176 176 3901472 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 88 1 4399818
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_88 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_88_1.
have Efinal : edge_contract 8380417 2 1 176 177 4399818
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 176 177 4399818
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 177 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_177 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 176 177 4399818 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 177).
have T7 := trace_cons_intro 8380417 1 (2,1,4399818) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176) (slice (SourceRefinement_MLDSAAdapter.observe out) 177) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3901472) [(2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176) [slice (SourceRefinement_MLDSAAdapter.observe out) 177] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6663429) [(2,2,3901472); (2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 177] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,6663429); (2,2,3901472); (2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 177] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 177] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 177] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 177] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,3901472); (2,1,4399818)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 176; slice (SourceRefinement_MLDSAAdapter.observe out) 177] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_177 /states_177 /=.
qed.

(* CONTROL: LEAF_COORDINATE_177 *)
lemma leaf_177_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (177+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 177 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 177)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 177) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 177) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 177 SourceRefinement_MLDSAAdapter.leaf_index_177.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_177_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_177 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_177 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 177) 256 (SplitTree_MLDSAData.path 177)
    (states_177 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 177) 256
  (SplitTree_MLDSAData.path 177) (states_177 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_178 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178;
   slice (SourceRefinement_MLDSAAdapter.observe out) 178].

lemma path_shape_178 : SplitTree_MLDSAData.path 178 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,2569011)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_178 /=. qed.

lemma states_first_178 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_178 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_178 /first_state /slice /=. qed.

lemma states_last_178 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_178 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 178.
proof. by rewrite /states_178 /final_state /=. qed.

lemma leaf_178_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 178) (states_178 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 0 6663429
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_22_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 176 6663429 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 44 1 4478945
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_44 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_44_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 176 178 4478945 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 89 0 2569011
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_89 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_89_0.
have Efinal : edge_contract 8380417 2 1 178 178 2569011
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 178 178 2569011
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 178 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_178 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 178 178 2569011 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 178).
have T7 := trace_cons_intro 8380417 1 (2,1,2569011) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178) (slice (SourceRefinement_MLDSAAdapter.observe out) 178) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4478945) [(2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178) [slice (SourceRefinement_MLDSAAdapter.observe out) 178] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6663429) [(2,2,4478945); (2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 178] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,6663429); (2,2,4478945); (2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 178] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 178] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 178] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 178] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,2569011)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 178] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_178 /states_178 /=.
qed.

(* CONTROL: LEAF_COORDINATE_178 *)
lemma leaf_178_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (178+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 178 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 178)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 178) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 178) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 178 SourceRefinement_MLDSAAdapter.leaf_index_178.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_178_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_178 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_178 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 178) 256 (SplitTree_MLDSAData.path 178)
    (states_178 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 178) 256
  (SplitTree_MLDSAData.path 178) (states_178 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_179 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178;
   slice (SourceRefinement_MLDSAAdapter.observe out) 179].

lemma path_shape_179 : SplitTree_MLDSAData.path 179 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,5811406)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_179 /=. qed.

lemma states_first_179 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_179 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_179 /first_state /slice /=. qed.

lemma states_last_179 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_179 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 179.
proof. by rewrite /states_179 /final_state /=. qed.

lemma leaf_179_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 179) (states_179 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 0 6663429
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_22_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 176 6663429 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 44 1 4478945
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_44 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_44_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 176 178 4478945 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 89 1 5811406
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_89 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_89_1.
have Efinal : edge_contract 8380417 2 1 178 179 5811406
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 178 179 5811406
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 179 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_179 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 178 179 5811406 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 179).
have T7 := trace_cons_intro 8380417 1 (2,1,5811406) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178) (slice (SourceRefinement_MLDSAAdapter.observe out) 179) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4478945) [(2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178) [slice (SourceRefinement_MLDSAAdapter.observe out) 179] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6663429) [(2,2,4478945); (2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 179] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,6663429); (2,2,4478945); (2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 179] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 179] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 179] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 179] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,6663429); (2,2,4478945); (2,1,5811406)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 178; slice (SourceRefinement_MLDSAAdapter.observe out) 179] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_179 /states_179 /=.
qed.

(* CONTROL: LEAF_COORDINATE_179 *)
lemma leaf_179_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (179+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 179 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 179)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 179) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 179) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 179 SourceRefinement_MLDSAAdapter.leaf_index_179.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_179_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_179 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_179 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 179) 256 (SplitTree_MLDSAData.path 179)
    (states_179 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 179) 256
  (SplitTree_MLDSAData.path 179) (states_179 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_180 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180;
   slice (SourceRefinement_MLDSAAdapter.observe out) 180].

lemma path_shape_180 : SplitTree_MLDSAData.path 180 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,6764887)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_180 /=. qed.

lemma states_first_180 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_180 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_180 /first_state /slice /=. qed.

lemma states_last_180 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_180 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 180.
proof. by rewrite /states_180 /final_state /=. qed.

lemma leaf_180_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 180) (states_180 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 1 1716988
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_22_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 180 1716988 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 45 0 7153756
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_45 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_45_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 180 180 7153756 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 90 0 6764887
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_90 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_90_0.
have Efinal : edge_contract 8380417 2 1 180 180 6764887
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 180 180 6764887
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 180 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_180 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 180 180 6764887 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 180).
have T7 := trace_cons_intro 8380417 1 (2,1,6764887) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180) (slice (SourceRefinement_MLDSAAdapter.observe out) 180) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7153756) [(2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180) [slice (SourceRefinement_MLDSAAdapter.observe out) 180] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1716988) [(2,2,7153756); (2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 180] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,1716988); (2,2,7153756); (2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 180] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 180] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 180] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 180] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,6764887)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 180] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_180 /states_180 /=.
qed.

(* CONTROL: LEAF_COORDINATE_180 *)
lemma leaf_180_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (180+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 180 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 180)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 180) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 180) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 180 SourceRefinement_MLDSAAdapter.leaf_index_180.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_180_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_180 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_180 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 180) 256 (SplitTree_MLDSAData.path 180)
    (states_180 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 180) 256
  (SplitTree_MLDSAData.path 180) (states_180 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_181 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180;
   slice (SourceRefinement_MLDSAAdapter.observe out) 181].

lemma path_shape_181 : SplitTree_MLDSAData.path 181 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,1615530)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_181 /=. qed.

lemma states_first_181 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_181 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_181 /first_state /slice /=. qed.

lemma states_last_181 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_181 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 181.
proof. by rewrite /states_181 /final_state /=. qed.

lemma leaf_181_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 181) (states_181 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 1 1716988
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_22_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 180 1716988 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 45 0 7153756
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_45 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_45_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 180 180 7153756 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 90 1 1615530
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_90 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_90_1.
have Efinal : edge_contract 8380417 2 1 180 181 1615530
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 180 181 1615530
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 181 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_181 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 180 181 1615530 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 181).
have T7 := trace_cons_intro 8380417 1 (2,1,1615530) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180) (slice (SourceRefinement_MLDSAAdapter.observe out) 181) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7153756) [(2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180) [slice (SourceRefinement_MLDSAAdapter.observe out) 181] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1716988) [(2,2,7153756); (2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 181] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,1716988); (2,2,7153756); (2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 181] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 181] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 181] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 181] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,7153756); (2,1,1615530)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 180; slice (SourceRefinement_MLDSAAdapter.observe out) 181] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_181 /states_181 /=.
qed.

(* CONTROL: LEAF_COORDINATE_181 *)
lemma leaf_181_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (181+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 181 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 181)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 181) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 181) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 181 SourceRefinement_MLDSAAdapter.leaf_index_181.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_181_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_181 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_181 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 181) 256 (SplitTree_MLDSAData.path 181)
    (states_181 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 181) 256
  (SplitTree_MLDSAData.path 181) (states_181 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_182 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182;
   slice (SourceRefinement_MLDSAAdapter.observe out) 182].

lemma path_shape_182 : SplitTree_MLDSAData.path 182 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,1723229)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_182 /=. qed.

lemma states_first_182 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_182 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_182 /first_state /slice /=. qed.

lemma states_last_182 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_182 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 182.
proof. by rewrite /states_182 /final_state /=. qed.

lemma leaf_182_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 182) (states_182 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 1 1716988
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_22_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 180 1716988 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 45 1 1226661
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_45 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_45_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 180 182 1226661 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 91 0 1723229
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_91 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_91_0.
have Efinal : edge_contract 8380417 2 1 182 182 1723229
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 182 182 1723229
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 182 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_182 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 182 182 1723229 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 182).
have T7 := trace_cons_intro 8380417 1 (2,1,1723229) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182) (slice (SourceRefinement_MLDSAAdapter.observe out) 182) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1226661) [(2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182) [slice (SourceRefinement_MLDSAAdapter.observe out) 182] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1716988) [(2,2,1226661); (2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 182] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,1716988); (2,2,1226661); (2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 182] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 182] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 182] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 182] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,1723229)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 182] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_182 /states_182 /=.
qed.

(* CONTROL: LEAF_COORDINATE_182 *)
lemma leaf_182_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (182+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 182 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 182)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 182) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 182) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 182 SourceRefinement_MLDSAAdapter.leaf_index_182.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_182_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_182 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_182 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 182) 256 (SplitTree_MLDSAData.path 182)
    (states_182 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 182) 256
  (SplitTree_MLDSAData.path 182) (states_182 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_183 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182;
   slice (SourceRefinement_MLDSAAdapter.observe out) 183].

lemma path_shape_183 : SplitTree_MLDSAData.path 183 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,6657188)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_183 /=. qed.

lemma states_first_183 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_183 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_183 /first_state /slice /=. qed.

lemma states_last_183 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_183 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 183.
proof. by rewrite /states_183 /final_state /=. qed.

lemma leaf_183_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 183) (states_183 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 0 1460718
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_11_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 176 1460718 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 22 1 1716988
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_22_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 176 180 1716988 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 45 1 1226661
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_45 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_45_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 180 182 1226661 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 91 1 6657188
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_91 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_91_1.
have Efinal : edge_contract 8380417 2 1 182 183 6657188
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 182 183 6657188
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 183 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_183 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 182 183 6657188 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 183).
have T7 := trace_cons_intro 8380417 1 (2,1,6657188) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182) (slice (SourceRefinement_MLDSAAdapter.observe out) 183) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1226661) [(2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182) [slice (SourceRefinement_MLDSAAdapter.observe out) 183] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1716988) [(2,2,1226661); (2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 183] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1460718) [(2,4,1716988); (2,2,1226661); (2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 183] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 183] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 183] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 183] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,1460718); (2,4,1716988); (2,2,1226661); (2,1,6657188)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 180; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 182; slice (SourceRefinement_MLDSAAdapter.observe out) 183] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_183 /states_183 /=.
qed.

(* CONTROL: LEAF_COORDINATE_183 *)
lemma leaf_183_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (183+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 183 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 183)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 183) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 183) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 183 SourceRefinement_MLDSAAdapter.leaf_index_183.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_183_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_183 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_183 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 183) 256 (SplitTree_MLDSAData.path 183)
    (states_183 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 183) 256
  (SplitTree_MLDSAData.path 183) (states_183 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_184 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe out) 184].

lemma path_shape_184 : SplitTree_MLDSAData.path 184 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,1665318)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_184 /=. qed.

lemma states_first_184 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_184 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_184 /first_state /slice /=. qed.

lemma states_last_184 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_184 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 184.
proof. by rewrite /states_184 /final_state /=. qed.

lemma leaf_184_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 184) (states_184 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 0 4430364
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_23_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 184 4430364 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 46 0 2925816
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_46 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_46_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 184 184 2925816 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 92 0 1665318
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_92 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_92_0.
have Efinal : edge_contract 8380417 2 1 184 184 1665318
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 184 184 1665318
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 184 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_184 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 184 184 1665318 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 184).
have T7 := trace_cons_intro 8380417 1 (2,1,1665318) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184) (slice (SourceRefinement_MLDSAAdapter.observe out) 184) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2925816) [(2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184) [slice (SourceRefinement_MLDSAAdapter.observe out) 184] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4430364) [(2,2,2925816); (2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 184] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,4430364); (2,2,2925816); (2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 184] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 184] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 184] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 184] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,1665318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 184] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_184 /states_184 /=.
qed.

(* CONTROL: LEAF_COORDINATE_184 *)
lemma leaf_184_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (184+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 184 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 184)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 184) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 184) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 184 SourceRefinement_MLDSAAdapter.leaf_index_184.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_184_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_184 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_184 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 184) 256 (SplitTree_MLDSAData.path 184)
    (states_184 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 184) 256
  (SplitTree_MLDSAData.path 184) (states_184 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_185 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe out) 185].

lemma path_shape_185 : SplitTree_MLDSAData.path 185 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,6715099)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_185 /=. qed.

lemma states_first_185 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_185 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_185 /first_state /slice /=. qed.

lemma states_last_185 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_185 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 185.
proof. by rewrite /states_185 /final_state /=. qed.

lemma leaf_185_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 185) (states_185 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 0 4430364
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_23_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 184 4430364 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 46 0 2925816
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_46 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_46_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 184 184 2925816 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 92 1 6715099
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_92 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_92_1.
have Efinal : edge_contract 8380417 2 1 184 185 6715099
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 184 185 6715099
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 185 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_185 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 184 185 6715099 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 185).
have T7 := trace_cons_intro 8380417 1 (2,1,6715099) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184) (slice (SourceRefinement_MLDSAAdapter.observe out) 185) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2925816) [(2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184) [slice (SourceRefinement_MLDSAAdapter.observe out) 185] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4430364) [(2,2,2925816); (2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 185] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,4430364); (2,2,2925816); (2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 185] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 185] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 185] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 185] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,2925816); (2,1,6715099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 184; slice (SourceRefinement_MLDSAAdapter.observe out) 185] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_185 /states_185 /=.
qed.

(* CONTROL: LEAF_COORDINATE_185 *)
lemma leaf_185_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (185+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 185 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 185)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 185) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 185) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 185 SourceRefinement_MLDSAAdapter.leaf_index_185.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_185_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_185 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_185 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 185) 256 (SplitTree_MLDSAData.path 185)
    (states_185 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 185) 256
  (SplitTree_MLDSAData.path 185) (states_185 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_186 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186;
   slice (SourceRefinement_MLDSAAdapter.observe out) 186].

lemma path_shape_186 : SplitTree_MLDSAData.path 186 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,2028038)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_186 /=. qed.

lemma states_first_186 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_186 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_186 /first_state /slice /=. qed.

lemma states_last_186 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_186 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 186.
proof. by rewrite /states_186 /final_state /=. qed.

lemma leaf_186_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 186) (states_186 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 0 4430364
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_23_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 184 4430364 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 46 1 5454601
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_46 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_46_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 184 186 5454601 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 93 0 2028038
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_93 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_93_0.
have Efinal : edge_contract 8380417 2 1 186 186 2028038
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 186 186 2028038
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 186 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_186 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 186 186 2028038 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 186).
have T7 := trace_cons_intro 8380417 1 (2,1,2028038) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186) (slice (SourceRefinement_MLDSAAdapter.observe out) 186) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5454601) [(2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186) [slice (SourceRefinement_MLDSAAdapter.observe out) 186] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4430364) [(2,2,5454601); (2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 186] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,4430364); (2,2,5454601); (2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 186] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 186] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 186] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 186] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,2028038)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 186] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_186 /states_186 /=.
qed.

(* CONTROL: LEAF_COORDINATE_186 *)
lemma leaf_186_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (186+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 186 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 186)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 186) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 186) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 186 SourceRefinement_MLDSAAdapter.leaf_index_186.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_186_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_186 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_186 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 186) 256 (SplitTree_MLDSAData.path 186)
    (states_186 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 186) 256
  (SplitTree_MLDSAData.path 186) (states_186 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_187 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186;
   slice (SourceRefinement_MLDSAAdapter.observe out) 187].

lemma path_shape_187 : SplitTree_MLDSAData.path 187 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,6352379)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_187 /=. qed.

lemma states_first_187 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_187 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_187 /first_state /slice /=. qed.

lemma states_last_187 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_187 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 187.
proof. by rewrite /states_187 /final_state /=. qed.

lemma leaf_187_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 187) (states_187 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 0 4430364
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_23_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 184 4430364 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 46 1 5454601
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_46 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_46_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 184 186 5454601 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 93 1 6352379
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_93 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_93_1.
have Efinal : edge_contract 8380417 2 1 186 187 6352379
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 186 187 6352379
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 187 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_187 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 186 187 6352379 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 187).
have T7 := trace_cons_intro 8380417 1 (2,1,6352379) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186) (slice (SourceRefinement_MLDSAAdapter.observe out) 187) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5454601) [(2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186) [slice (SourceRefinement_MLDSAAdapter.observe out) 187] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4430364) [(2,2,5454601); (2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 187] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,4430364); (2,2,5454601); (2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 187] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 187] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 187] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 187] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,4430364); (2,2,5454601); (2,1,6352379)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 186; slice (SourceRefinement_MLDSAAdapter.observe out) 187] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_187 /states_187 /=.
qed.

(* CONTROL: LEAF_COORDINATE_187 *)
lemma leaf_187_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (187+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 187 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 187)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 187) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 187) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 187 SourceRefinement_MLDSAAdapter.leaf_index_187.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_187_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_187 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_187 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 187) 256 (SplitTree_MLDSAData.path 187)
    (states_187 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 187) 256
  (SplitTree_MLDSAData.path 187) (states_187 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_188 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188;
   slice (SourceRefinement_MLDSAAdapter.observe out) 188].

lemma path_shape_188 : SplitTree_MLDSAData.path 188 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,1163598)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_188 /=. qed.

lemma states_first_188 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_188 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_188 /first_state /slice /=. qed.

lemma states_last_188 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_188 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 188.
proof. by rewrite /states_188 /final_state /=. qed.

lemma leaf_188_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 188) (states_188 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 1 3950053
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_23_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 188 3950053 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 47 0 3374250
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_47 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_47_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 188 188 3374250 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 94 0 1163598
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_94 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_94_0.
have Efinal : edge_contract 8380417 2 1 188 188 1163598
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 188 188 1163598
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 188 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_188 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 188 188 1163598 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 188).
have T7 := trace_cons_intro 8380417 1 (2,1,1163598) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188) (slice (SourceRefinement_MLDSAAdapter.observe out) 188) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3374250) [(2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188) [slice (SourceRefinement_MLDSAAdapter.observe out) 188] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3950053) [(2,2,3374250); (2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 188] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,3950053); (2,2,3374250); (2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 188] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 188] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 188] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 188] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,1163598)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 188] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_188 /states_188 /=.
qed.

(* CONTROL: LEAF_COORDINATE_188 *)
lemma leaf_188_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (188+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 188 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 188)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 188) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 188) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 188 SourceRefinement_MLDSAAdapter.leaf_index_188.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_188_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_188 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_188 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 188) 256 (SplitTree_MLDSAData.path 188)
    (states_188 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 188) 256
  (SplitTree_MLDSAData.path 188) (states_188 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_189 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188;
   slice (SourceRefinement_MLDSAAdapter.observe out) 189].

lemma path_shape_189 : SplitTree_MLDSAData.path 189 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,7216819)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_189 /=. qed.

lemma states_first_189 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_189 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_189 /first_state /slice /=. qed.

lemma states_last_189 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_189 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 189.
proof. by rewrite /states_189 /final_state /=. qed.

lemma leaf_189_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 189) (states_189 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 1 3950053
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_23_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 188 3950053 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 47 0 3374250
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_47 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_47_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 188 188 3374250 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 94 1 7216819
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_94 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_94_1.
have Efinal : edge_contract 8380417 2 1 188 189 7216819
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 188 189 7216819
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 189 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_189 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 188 189 7216819 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 189).
have T7 := trace_cons_intro 8380417 1 (2,1,7216819) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188) (slice (SourceRefinement_MLDSAAdapter.observe out) 189) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3374250) [(2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188) [slice (SourceRefinement_MLDSAAdapter.observe out) 189] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3950053) [(2,2,3374250); (2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 189] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,3950053); (2,2,3374250); (2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 189] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 189] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 189] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 189] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,3374250); (2,1,7216819)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 188; slice (SourceRefinement_MLDSAAdapter.observe out) 189] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_189 /states_189 /=.
qed.

(* CONTROL: LEAF_COORDINATE_189 *)
lemma leaf_189_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (189+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 189 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 189)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 189) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 189) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 189 SourceRefinement_MLDSAAdapter.leaf_index_189.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_189_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_189 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_189 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 189) 256 (SplitTree_MLDSAData.path 189)
    (states_189 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 189) 256
  (SplitTree_MLDSAData.path 189) (states_189 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_190 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190;
   slice (SourceRefinement_MLDSAAdapter.observe out) 190].

lemma path_shape_190 : SplitTree_MLDSAData.path 190 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,5011144)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_190 /=. qed.

lemma states_first_190 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_190 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_190 /first_state /slice /=. qed.

lemma states_last_190 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_190 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 190.
proof. by rewrite /states_190 /final_state /=. qed.

lemma leaf_190_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 190) (states_190 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 1 3950053
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_23_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 188 3950053 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 47 1 5006167
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_47 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_47_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 188 190 5006167 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 95 0 5011144
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_95 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_95_0.
have Efinal : edge_contract 8380417 2 1 190 190 5011144
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 190 190 5011144
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 190 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_190 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 190 190 5011144 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 190).
have T7 := trace_cons_intro 8380417 1 (2,1,5011144) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190) (slice (SourceRefinement_MLDSAAdapter.observe out) 190) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5006167) [(2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190) [slice (SourceRefinement_MLDSAAdapter.observe out) 190] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3950053) [(2,2,5006167); (2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 190] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,3950053); (2,2,5006167); (2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 190] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 190] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 190] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 190] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,5011144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 190] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_190 /states_190 /=.
qed.

(* CONTROL: LEAF_COORDINATE_190 *)
lemma leaf_190_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (190+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 190 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 190)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 190) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 190) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 190 SourceRefinement_MLDSAAdapter.leaf_index_190.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_190_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_190 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_190 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 190) 256 (SplitTree_MLDSAData.path 190)
    (states_190 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 190) 256
  (SplitTree_MLDSAData.path 190) (states_190 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_191 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190;
   slice (SourceRefinement_MLDSAAdapter.observe out) 191].

lemma path_shape_191 : SplitTree_MLDSAData.path 191 = [(2,128,3572223); (2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,3369273)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_191 /=. qed.

lemma states_first_191 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_191 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_191 /first_state /slice /=. qed.

lemma states_last_191 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_191 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 191.
proof. by rewrite /states_191 /final_state /=. qed.

lemma leaf_191_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 191) (states_191 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 1 3572223
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_0_0_1.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 128 3572223 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 1 0 3761513
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_1_1_0.
have C1 := edge_to_coefficient_contract 8380417 2 64 128 128 3761513 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 1 3145678
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_2_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 160 3145678 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 5 1 1005239
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_5_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 160 176 1005239 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 11 1 6919699
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_11_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 176 184 6919699 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 23 1 3950053
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_23_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 184 188 3950053 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 47 1 5006167
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_47 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_47_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 188 190 5006167 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 95 1 3369273
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_95 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_95_1.
have Efinal : edge_contract 8380417 2 1 190 191 3369273
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 190 191 3369273
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 191 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_191 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 190 191 3369273 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 191).
have T7 := trace_cons_intro 8380417 1 (2,1,3369273) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190) (slice (SourceRefinement_MLDSAAdapter.observe out) 191) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5006167) [(2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190) [slice (SourceRefinement_MLDSAAdapter.observe out) 191] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3950053) [(2,2,5006167); (2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 191] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6919699) [(2,4,3950053); (2,2,5006167); (2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 191] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,1005239) [(2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 191] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3145678) [(2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 191] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 191] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,3145678); (2,16,1005239); (2,8,6919699); (2,4,3950053); (2,2,5006167); (2,1,3369273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 160; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 176; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 184; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 188; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 190; slice (SourceRefinement_MLDSAAdapter.observe out) 191] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_191 /states_191 /=.
qed.

(* CONTROL: LEAF_COORDINATE_191 *)
lemma leaf_191_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (191+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 191 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 191)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 191) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 191) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 191 SourceRefinement_MLDSAAdapter.leaf_index_191.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_191_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_191 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_191 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 191) 256 (SplitTree_MLDSAData.path 191)
    (states_191 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 191) 256
  (SplitTree_MLDSAData.path 191) (states_191 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_160_192_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 160<=k<192 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=160) => E160.
+ rewrite E160 /=; exact (leaf_160_refinement ap out trace Hrelation).
case (k=161) => E161.
+ rewrite E161 /=; exact (leaf_161_refinement ap out trace Hrelation).
case (k=162) => E162.
+ rewrite E162 /=; exact (leaf_162_refinement ap out trace Hrelation).
case (k=163) => E163.
+ rewrite E163 /=; exact (leaf_163_refinement ap out trace Hrelation).
case (k=164) => E164.
+ rewrite E164 /=; exact (leaf_164_refinement ap out trace Hrelation).
case (k=165) => E165.
+ rewrite E165 /=; exact (leaf_165_refinement ap out trace Hrelation).
case (k=166) => E166.
+ rewrite E166 /=; exact (leaf_166_refinement ap out trace Hrelation).
case (k=167) => E167.
+ rewrite E167 /=; exact (leaf_167_refinement ap out trace Hrelation).
case (k=168) => E168.
+ rewrite E168 /=; exact (leaf_168_refinement ap out trace Hrelation).
case (k=169) => E169.
+ rewrite E169 /=; exact (leaf_169_refinement ap out trace Hrelation).
case (k=170) => E170.
+ rewrite E170 /=; exact (leaf_170_refinement ap out trace Hrelation).
case (k=171) => E171.
+ rewrite E171 /=; exact (leaf_171_refinement ap out trace Hrelation).
case (k=172) => E172.
+ rewrite E172 /=; exact (leaf_172_refinement ap out trace Hrelation).
case (k=173) => E173.
+ rewrite E173 /=; exact (leaf_173_refinement ap out trace Hrelation).
case (k=174) => E174.
+ rewrite E174 /=; exact (leaf_174_refinement ap out trace Hrelation).
case (k=175) => E175.
+ rewrite E175 /=; exact (leaf_175_refinement ap out trace Hrelation).
case (k=176) => E176.
+ rewrite E176 /=; exact (leaf_176_refinement ap out trace Hrelation).
case (k=177) => E177.
+ rewrite E177 /=; exact (leaf_177_refinement ap out trace Hrelation).
case (k=178) => E178.
+ rewrite E178 /=; exact (leaf_178_refinement ap out trace Hrelation).
case (k=179) => E179.
+ rewrite E179 /=; exact (leaf_179_refinement ap out trace Hrelation).
case (k=180) => E180.
+ rewrite E180 /=; exact (leaf_180_refinement ap out trace Hrelation).
case (k=181) => E181.
+ rewrite E181 /=; exact (leaf_181_refinement ap out trace Hrelation).
case (k=182) => E182.
+ rewrite E182 /=; exact (leaf_182_refinement ap out trace Hrelation).
case (k=183) => E183.
+ rewrite E183 /=; exact (leaf_183_refinement ap out trace Hrelation).
case (k=184) => E184.
+ rewrite E184 /=; exact (leaf_184_refinement ap out trace Hrelation).
case (k=185) => E185.
+ rewrite E185 /=; exact (leaf_185_refinement ap out trace Hrelation).
case (k=186) => E186.
+ rewrite E186 /=; exact (leaf_186_refinement ap out trace Hrelation).
case (k=187) => E187.
+ rewrite E187 /=; exact (leaf_187_refinement ap out trace Hrelation).
case (k=188) => E188.
+ rewrite E188 /=; exact (leaf_188_refinement ap out trace Hrelation).
case (k=189) => E189.
+ rewrite E189 /=; exact (leaf_189_refinement ap out trace Hrelation).
case (k=190) => E190.
+ rewrite E190 /=; exact (leaf_190_refinement ap out trace Hrelation).
have -> : k=191 by smt().
rewrite /=; exact (leaf_191_refinement ap out trace Hrelation).
qed.
