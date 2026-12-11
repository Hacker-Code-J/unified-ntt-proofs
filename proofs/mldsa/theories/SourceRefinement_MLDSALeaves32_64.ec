require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_32 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe out) 32].

lemma path_shape_32 : SplitTree_MLDSAData.path 32 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,8352605)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_32 /=. qed.

lemma states_first_32 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_32 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_32 /first_state /slice /=. qed.

lemma states_last_32 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_32 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 32.
proof. by rewrite /states_32 /final_state /=. qed.

lemma leaf_32_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 32) (states_32 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 0 5269599
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_4_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 32 5269599 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 8 0 2508980
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_8_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 32 32 2508980 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 16 0 8352605
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_16_0.
have Efinal : edge_contract 8380417 2 1 32 32 8352605
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 32 32 8352605
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 32 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_32 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 32 32 8352605 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 32).
have T7 := trace_cons_intro 8380417 1 (2,1,8352605) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32) (slice (SourceRefinement_MLDSAAdapter.observe out) 32) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2508980) [(2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32) [slice (SourceRefinement_MLDSAAdapter.observe out) 32] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5269599) [(2,2,2508980); (2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 32] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,5269599); (2,2,2508980); (2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 32] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 32] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 32] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 32] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,8352605)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 32] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_32 /states_32 /=.
qed.

(* CONTROL: LEAF_COORDINATE_32 *)
lemma leaf_32_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (32+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 32 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 32)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 32) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 32) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 32 SourceRefinement_MLDSAAdapter.leaf_index_32.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_32_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_32 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_32 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 32) 256 (SplitTree_MLDSAData.path 32)
    (states_32 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 32) 256
  (SplitTree_MLDSAData.path 32) (states_32 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_33 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe out) 33].

lemma path_shape_33 : SplitTree_MLDSAData.path 33 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,27812)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_33 /=. qed.

lemma states_first_33 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_33 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_33 /first_state /slice /=. qed.

lemma states_last_33 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_33 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 33.
proof. by rewrite /states_33 /final_state /=. qed.

lemma leaf_33_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 33) (states_33 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 0 5269599
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_4_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 32 5269599 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 8 0 2508980
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_8_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 32 32 2508980 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 16 1 27812
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_16_1.
have Efinal : edge_contract 8380417 2 1 32 33 27812
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 32 33 27812
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 33 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_33 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 32 33 27812 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 33).
have T7 := trace_cons_intro 8380417 1 (2,1,27812) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32) (slice (SourceRefinement_MLDSAAdapter.observe out) 33) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2508980) [(2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32) [slice (SourceRefinement_MLDSAAdapter.observe out) 33] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5269599) [(2,2,2508980); (2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 33] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,5269599); (2,2,2508980); (2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 33] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 33] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 33] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 33] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,2508980); (2,1,27812)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 32; slice (SourceRefinement_MLDSAAdapter.observe out) 33] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_33 /states_33 /=.
qed.

(* CONTROL: LEAF_COORDINATE_33 *)
lemma leaf_33_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (33+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 33 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 33)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 33) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 33) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 33 SourceRefinement_MLDSAAdapter.leaf_index_33.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_33_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_33 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_33 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 33) 256 (SplitTree_MLDSAData.path 33)
    (states_33 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 33) 256
  (SplitTree_MLDSAData.path 33) (states_33 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_34 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34;
   slice (SourceRefinement_MLDSAAdapter.observe out) 34].

lemma path_shape_34 : SplitTree_MLDSAData.path 34 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,822541)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_34 /=. qed.

lemma states_first_34 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_34 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_34 /first_state /slice /=. qed.

lemma states_last_34 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_34 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 34.
proof. by rewrite /states_34 /final_state /=. qed.

lemma leaf_34_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 34) (states_34 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 0 5269599
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_4_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 32 5269599 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 8 1 5871437
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_8_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 32 34 5871437 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 17 0 822541
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_17_0.
have Efinal : edge_contract 8380417 2 1 34 34 822541
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 34 34 822541
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 34 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_34 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 34 34 822541 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 34).
have T7 := trace_cons_intro 8380417 1 (2,1,822541) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34) (slice (SourceRefinement_MLDSAAdapter.observe out) 34) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5871437) [(2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34) [slice (SourceRefinement_MLDSAAdapter.observe out) 34] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5269599) [(2,2,5871437); (2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 34] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,5269599); (2,2,5871437); (2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 34] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 34] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 34] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 34] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,822541)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 34] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_34 /states_34 /=.
qed.

(* CONTROL: LEAF_COORDINATE_34 *)
lemma leaf_34_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (34+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 34 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 34)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 34) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 34) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 34 SourceRefinement_MLDSAAdapter.leaf_index_34.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_34_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_34 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_34 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 34) 256 (SplitTree_MLDSAData.path 34)
    (states_34 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 34) 256
  (SplitTree_MLDSAData.path 34) (states_34 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_35 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34;
   slice (SourceRefinement_MLDSAAdapter.observe out) 35].

lemma path_shape_35 : SplitTree_MLDSAData.path 35 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,7557876)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_35 /=. qed.

lemma states_first_35 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_35 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_35 /first_state /slice /=. qed.

lemma states_last_35 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_35 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 35.
proof. by rewrite /states_35 /final_state /=. qed.

lemma leaf_35_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 35) (states_35 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 0 5269599
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_4_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 32 5269599 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 8 1 5871437
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_8_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 32 34 5871437 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 17 1 7557876
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_17_1.
have Efinal : edge_contract 8380417 2 1 34 35 7557876
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 34 35 7557876
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 35 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_35 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 34 35 7557876 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 35).
have T7 := trace_cons_intro 8380417 1 (2,1,7557876) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34) (slice (SourceRefinement_MLDSAAdapter.observe out) 35) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5871437) [(2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34) [slice (SourceRefinement_MLDSAAdapter.observe out) 35] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5269599) [(2,2,5871437); (2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 35] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,5269599); (2,2,5871437); (2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 35] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 35] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 35] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 35] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,5269599); (2,2,5871437); (2,1,7557876)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 34; slice (SourceRefinement_MLDSAAdapter.observe out) 35] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_35 /states_35 /=.
qed.

(* CONTROL: LEAF_COORDINATE_35 *)
lemma leaf_35_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (35+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 35 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 35)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 35) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 35) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 35 SourceRefinement_MLDSAAdapter.leaf_index_35.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_35_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_35 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_35 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 35) 256 (SplitTree_MLDSAData.path 35)
    (states_35 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 35) 256
  (SplitTree_MLDSAData.path 35) (states_35 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_36 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36;
   slice (SourceRefinement_MLDSAAdapter.observe out) 36].

lemma path_shape_36 : SplitTree_MLDSAData.path 36 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,1009365)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_36 /=. qed.

lemma states_first_36 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_36 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_36 /first_state /slice /=. qed.

lemma states_last_36 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_36 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 36.
proof. by rewrite /states_36 /final_state /=. qed.

lemma leaf_36_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 36) (states_36 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 1 3110818
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_4_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 36 3110818 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 9 0 2028118
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_9_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 36 36 2028118 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 18 0 1009365
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_18_0.
have Efinal : edge_contract 8380417 2 1 36 36 1009365
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 36 36 1009365
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 36 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_36 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 36 36 1009365 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 36).
have T7 := trace_cons_intro 8380417 1 (2,1,1009365) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36) (slice (SourceRefinement_MLDSAAdapter.observe out) 36) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2028118) [(2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36) [slice (SourceRefinement_MLDSAAdapter.observe out) 36] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3110818) [(2,2,2028118); (2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 36] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,3110818); (2,2,2028118); (2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 36] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 36] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 36] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 36] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,1009365)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 36] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_36 /states_36 /=.
qed.

(* CONTROL: LEAF_COORDINATE_36 *)
lemma leaf_36_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (36+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 36 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 36)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 36) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 36) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 36 SourceRefinement_MLDSAAdapter.leaf_index_36.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_36_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_36 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_36 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 36) 256 (SplitTree_MLDSAData.path 36)
    (states_36 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 36) 256
  (SplitTree_MLDSAData.path 36) (states_36 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_37 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36;
   slice (SourceRefinement_MLDSAAdapter.observe out) 37].

lemma path_shape_37 : SplitTree_MLDSAData.path 37 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,7371052)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_37 /=. qed.

lemma states_first_37 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_37 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_37 /first_state /slice /=. qed.

lemma states_last_37 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_37 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 37.
proof. by rewrite /states_37 /final_state /=. qed.

lemma leaf_37_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 37) (states_37 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 1 3110818
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_4_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 36 3110818 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 9 0 2028118
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_9_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 36 36 2028118 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 18 1 7371052
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_18_1.
have Efinal : edge_contract 8380417 2 1 36 37 7371052
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 36 37 7371052
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 37 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_37 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 36 37 7371052 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 37).
have T7 := trace_cons_intro 8380417 1 (2,1,7371052) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36) (slice (SourceRefinement_MLDSAAdapter.observe out) 37) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2028118) [(2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36) [slice (SourceRefinement_MLDSAAdapter.observe out) 37] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3110818) [(2,2,2028118); (2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 37] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,3110818); (2,2,2028118); (2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 37] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 37] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 37] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 37] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,2028118); (2,1,7371052)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 36; slice (SourceRefinement_MLDSAAdapter.observe out) 37] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_37 /states_37 /=.
qed.

(* CONTROL: LEAF_COORDINATE_37 *)
lemma leaf_37_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (37+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 37 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 37)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 37) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 37) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 37 SourceRefinement_MLDSAAdapter.leaf_index_37.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_37_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_37 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_37 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 37) 256 (SplitTree_MLDSAData.path 37)
    (states_37 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 37) 256
  (SplitTree_MLDSAData.path 37) (states_37 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_38 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38;
   slice (SourceRefinement_MLDSAAdapter.observe out) 38].

lemma path_shape_38 : SplitTree_MLDSAData.path 38 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,5926272)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_38 /=. qed.

lemma states_first_38 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_38 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_38 /first_state /slice /=. qed.

lemma states_last_38 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_38 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 38.
proof. by rewrite /states_38 /final_state /=. qed.

lemma leaf_38_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 38) (states_38 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 1 3110818
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_4_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 36 3110818 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 9 1 6352299
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_9_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 36 38 6352299 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 19 0 5926272
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_19_0.
have Efinal : edge_contract 8380417 2 1 38 38 5926272
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 38 38 5926272
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 38 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_38 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 38 38 5926272 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 38).
have T7 := trace_cons_intro 8380417 1 (2,1,5926272) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38) (slice (SourceRefinement_MLDSAAdapter.observe out) 38) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6352299) [(2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38) [slice (SourceRefinement_MLDSAAdapter.observe out) 38] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3110818) [(2,2,6352299); (2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 38] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,3110818); (2,2,6352299); (2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 38] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 38] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 38] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 38] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,5926272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 38] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_38 /states_38 /=.
qed.

(* CONTROL: LEAF_COORDINATE_38 *)
lemma leaf_38_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (38+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 38 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 38)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 38) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 38) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 38 SourceRefinement_MLDSAAdapter.leaf_index_38.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_38_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_38 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_38 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 38) 256 (SplitTree_MLDSAData.path 38)
    (states_38 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 38) 256
  (SplitTree_MLDSAData.path 38) (states_38 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_39 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38;
   slice (SourceRefinement_MLDSAAdapter.observe out) 39].

lemma path_shape_39 : SplitTree_MLDSAData.path 39 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,2454145)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_39 /=. qed.

lemma states_first_39 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_39 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_39 /first_state /slice /=. qed.

lemma states_last_39 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_39 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 39.
proof. by rewrite /states_39 /final_state /=. qed.

lemma leaf_39_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 39) (states_39 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 0 2663378
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_2_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 32 2663378 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 4 1 3110818
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_4_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 32 36 3110818 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 9 1 6352299
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_9_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 36 38 6352299 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 19 1 2454145
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_19_1.
have Efinal : edge_contract 8380417 2 1 38 39 2454145
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 38 39 2454145
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 39 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_39 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 38 39 2454145 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 39).
have T7 := trace_cons_intro 8380417 1 (2,1,2454145) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38) (slice (SourceRefinement_MLDSAAdapter.observe out) 39) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6352299) [(2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38) [slice (SourceRefinement_MLDSAAdapter.observe out) 39] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3110818) [(2,2,6352299); (2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 39] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,2663378) [(2,4,3110818); (2,2,6352299); (2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 39] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 39] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 39] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 39] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,2663378); (2,4,3110818); (2,2,6352299); (2,1,2454145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 36; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 38; slice (SourceRefinement_MLDSAAdapter.observe out) 39] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_39 /states_39 /=.
qed.

(* CONTROL: LEAF_COORDINATE_39 *)
lemma leaf_39_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (39+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 39 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 39)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 39) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 39) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 39 SourceRefinement_MLDSAAdapter.leaf_index_39.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_39_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_39 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_39 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 39) 256 (SplitTree_MLDSAData.path 39)
    (states_39 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 39) 256
  (SplitTree_MLDSAData.path 39) (states_39 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_40 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe out) 40].

lemma path_shape_40 : SplitTree_MLDSAData.path 40 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,6400920)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_40 /=. qed.

lemma states_first_40 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_40 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_40 /first_state /slice /=. qed.

lemma states_last_40 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_40 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 40.
proof. by rewrite /states_40 /final_state /=. qed.

lemma leaf_40_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 40) (states_40 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 0 2101410
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_5_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 40 2101410 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 10 0 1937570
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_10_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 40 40 1937570 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 20 0 6400920
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_20_0.
have Efinal : edge_contract 8380417 2 1 40 40 6400920
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 40 40 6400920
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 40 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_40 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 40 40 6400920 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 40).
have T7 := trace_cons_intro 8380417 1 (2,1,6400920) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40) (slice (SourceRefinement_MLDSAAdapter.observe out) 40) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1937570) [(2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40) [slice (SourceRefinement_MLDSAAdapter.observe out) 40] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2101410) [(2,2,1937570); (2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 40] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,2101410); (2,2,1937570); (2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 40] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 40] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 40] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 40] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,6400920)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 40] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_40 /states_40 /=.
qed.

(* CONTROL: LEAF_COORDINATE_40 *)
lemma leaf_40_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (40+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 40 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 40)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 40) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 40) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 40 SourceRefinement_MLDSAAdapter.leaf_index_40.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_40_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_40 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_40 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 40) 256 (SplitTree_MLDSAData.path 40)
    (states_40 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 40) 256
  (SplitTree_MLDSAData.path 40) (states_40 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_41 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe out) 41].

lemma path_shape_41 : SplitTree_MLDSAData.path 41 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,1979497)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_41 /=. qed.

lemma states_first_41 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_41 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_41 /first_state /slice /=. qed.

lemma states_last_41 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_41 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 41.
proof. by rewrite /states_41 /final_state /=. qed.

lemma leaf_41_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 41) (states_41 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 0 2101410
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_5_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 40 2101410 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 10 0 1937570
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_10_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 40 40 1937570 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 20 1 1979497
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_20_1.
have Efinal : edge_contract 8380417 2 1 40 41 1979497
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 40 41 1979497
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 41 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_41 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 40 41 1979497 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 41).
have T7 := trace_cons_intro 8380417 1 (2,1,1979497) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40) (slice (SourceRefinement_MLDSAAdapter.observe out) 41) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1937570) [(2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40) [slice (SourceRefinement_MLDSAAdapter.observe out) 41] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2101410) [(2,2,1937570); (2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 41] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,2101410); (2,2,1937570); (2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 41] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 41] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 41] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 41] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,1937570); (2,1,1979497)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 40; slice (SourceRefinement_MLDSAAdapter.observe out) 41] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_41 /states_41 /=.
qed.

(* CONTROL: LEAF_COORDINATE_41 *)
lemma leaf_41_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (41+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 41 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 41)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 41) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 41) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 41 SourceRefinement_MLDSAAdapter.leaf_index_41.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_41_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_41 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_41 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 41) 256 (SplitTree_MLDSAData.path 41)
    (states_41 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 41) 256
  (SplitTree_MLDSAData.path 41) (states_41 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_42 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42;
   slice (SourceRefinement_MLDSAAdapter.observe out) 42].

lemma path_shape_42 : SplitTree_MLDSAData.path 42 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,1596822)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_42 /=. qed.

lemma states_first_42 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_42 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_42 /first_state /slice /=. qed.

lemma states_last_42 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_42 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 42.
proof. by rewrite /states_42 /final_state /=. qed.

lemma leaf_42_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 42) (states_42 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 0 2101410
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_5_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 40 2101410 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 10 1 6442847
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_10_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 40 42 6442847 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 21 0 1596822
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_21_0.
have Efinal : edge_contract 8380417 2 1 42 42 1596822
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 42 42 1596822
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 42 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_42 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 42 42 1596822 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 42).
have T7 := trace_cons_intro 8380417 1 (2,1,1596822) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42) (slice (SourceRefinement_MLDSAAdapter.observe out) 42) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6442847) [(2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42) [slice (SourceRefinement_MLDSAAdapter.observe out) 42] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2101410) [(2,2,6442847); (2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 42] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,2101410); (2,2,6442847); (2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 42] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 42] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 42] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 42] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,1596822)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 42] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_42 /states_42 /=.
qed.

(* CONTROL: LEAF_COORDINATE_42 *)
lemma leaf_42_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (42+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 42 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 42)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 42) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 42) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 42 SourceRefinement_MLDSAAdapter.leaf_index_42.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_42_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_42 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_42 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 42) 256 (SplitTree_MLDSAData.path 42)
    (states_42 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 42) 256
  (SplitTree_MLDSAData.path 42) (states_42 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_43 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42;
   slice (SourceRefinement_MLDSAAdapter.observe out) 43].

lemma path_shape_43 : SplitTree_MLDSAData.path 43 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,6783595)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_43 /=. qed.

lemma states_first_43 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_43 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_43 /first_state /slice /=. qed.

lemma states_last_43 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_43 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 43.
proof. by rewrite /states_43 /final_state /=. qed.

lemma leaf_43_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 43) (states_43 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 0 2101410
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_5_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 40 2101410 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 10 1 6442847
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_10_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 40 42 6442847 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 21 1 6783595
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_21_1.
have Efinal : edge_contract 8380417 2 1 42 43 6783595
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 42 43 6783595
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 43 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_43 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 42 43 6783595 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 43).
have T7 := trace_cons_intro 8380417 1 (2,1,6783595) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42) (slice (SourceRefinement_MLDSAAdapter.observe out) 43) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6442847) [(2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42) [slice (SourceRefinement_MLDSAAdapter.observe out) 43] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2101410) [(2,2,6442847); (2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 43] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,2101410); (2,2,6442847); (2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 43] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 43] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 43] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 43] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,2101410); (2,2,6442847); (2,1,6783595)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 42; slice (SourceRefinement_MLDSAAdapter.observe out) 43] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_43 /states_43 /=.
qed.

(* CONTROL: LEAF_COORDINATE_43 *)
lemma leaf_43_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (43+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 43 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 43)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 43) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 43) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 43 SourceRefinement_MLDSAAdapter.leaf_index_43.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_43_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_43 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_43 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 43) 256 (SplitTree_MLDSAData.path 43)
    (states_43 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 43) 256
  (SplitTree_MLDSAData.path 43) (states_43 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_44 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44;
   slice (SourceRefinement_MLDSAAdapter.observe out) 44].

lemma path_shape_44 : SplitTree_MLDSAData.path 44 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,4423473)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_44 /=. qed.

lemma states_first_44 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_44 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_44 /first_state /slice /=. qed.

lemma states_last_44 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_44 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 44.
proof. by rewrite /states_44 /final_state /=. qed.

lemma leaf_44_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 44) (states_44 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 1 6279007
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_5_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 44 6279007 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 11 0 4564692
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_11_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 44 44 4564692 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 22 0 4423473
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_22_0.
have Efinal : edge_contract 8380417 2 1 44 44 4423473
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 44 44 4423473
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 44 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_44 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 44 44 4423473 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 44).
have T7 := trace_cons_intro 8380417 1 (2,1,4423473) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44) (slice (SourceRefinement_MLDSAAdapter.observe out) 44) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4564692) [(2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44) [slice (SourceRefinement_MLDSAAdapter.observe out) 44] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6279007) [(2,2,4564692); (2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 44] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,6279007); (2,2,4564692); (2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 44] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 44] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 44] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 44] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,4423473)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 44] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_44 /states_44 /=.
qed.

(* CONTROL: LEAF_COORDINATE_44 *)
lemma leaf_44_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (44+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 44 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 44)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 44) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 44) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 44 SourceRefinement_MLDSAAdapter.leaf_index_44.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_44_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_44 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_44 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 44) 256 (SplitTree_MLDSAData.path 44)
    (states_44 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 44) 256
  (SplitTree_MLDSAData.path 44) (states_44 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_45 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44;
   slice (SourceRefinement_MLDSAAdapter.observe out) 45].

lemma path_shape_45 : SplitTree_MLDSAData.path 45 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,3956944)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_45 /=. qed.

lemma states_first_45 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_45 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_45 /first_state /slice /=. qed.

lemma states_last_45 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_45 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 45.
proof. by rewrite /states_45 /final_state /=. qed.

lemma leaf_45_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 45) (states_45 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 1 6279007
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_5_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 44 6279007 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 11 0 4564692
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_11_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 44 44 4564692 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 22 1 3956944
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_22_1.
have Efinal : edge_contract 8380417 2 1 44 45 3956944
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 44 45 3956944
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 45 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_45 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 44 45 3956944 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 45).
have T7 := trace_cons_intro 8380417 1 (2,1,3956944) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44) (slice (SourceRefinement_MLDSAAdapter.observe out) 45) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4564692) [(2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44) [slice (SourceRefinement_MLDSAAdapter.observe out) 45] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6279007) [(2,2,4564692); (2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 45] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,6279007); (2,2,4564692); (2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 45] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 45] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 45] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 45] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,4564692); (2,1,3956944)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 44; slice (SourceRefinement_MLDSAAdapter.observe out) 45] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_45 /states_45 /=.
qed.

(* CONTROL: LEAF_COORDINATE_45 *)
lemma leaf_45_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (45+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 45 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 45)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 45) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 45) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 45 SourceRefinement_MLDSAAdapter.leaf_index_45.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_45_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_45 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_45 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 45) 256 (SplitTree_MLDSAData.path 45)
    (states_45 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 45) 256
  (SplitTree_MLDSAData.path 45) (states_45 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_46 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46;
   slice (SourceRefinement_MLDSAAdapter.observe out) 46].

lemma path_shape_46 : SplitTree_MLDSAData.path 46 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,4620952)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_46 /=. qed.

lemma states_first_46 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_46 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_46 /first_state /slice /=. qed.

lemma states_last_46 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_46 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 46.
proof. by rewrite /states_46 /final_state /=. qed.

lemma leaf_46_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 46) (states_46 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 1 6279007
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_5_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 44 6279007 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 11 1 3815725
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_11_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 44 46 3815725 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 23 0 4620952
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_23_0.
have Efinal : edge_contract 8380417 2 1 46 46 4620952
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 46 46 4620952
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 46 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_46 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 46 46 4620952 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 46).
have T7 := trace_cons_intro 8380417 1 (2,1,4620952) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46) (slice (SourceRefinement_MLDSAAdapter.observe out) 46) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3815725) [(2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46) [slice (SourceRefinement_MLDSAAdapter.observe out) 46] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6279007) [(2,2,3815725); (2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 46] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,6279007); (2,2,3815725); (2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 46] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 46] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 46] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 46] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,4620952)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 46] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_46 /states_46 /=.
qed.

(* CONTROL: LEAF_COORDINATE_46 *)
lemma leaf_46_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (46+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 46 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 46)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 46) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 46) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 46 SourceRefinement_MLDSAAdapter.leaf_index_46.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_46_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_46 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_46 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 46) 256 (SplitTree_MLDSAData.path 46)
    (states_46 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 46) 256
  (SplitTree_MLDSAData.path 46) (states_46 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_47 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46;
   slice (SourceRefinement_MLDSAAdapter.observe out) 47].

lemma path_shape_47 : SplitTree_MLDSAData.path 47 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,3759465)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_47 /=. qed.

lemma states_first_47 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_47 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_47 /first_state /slice /=. qed.

lemma states_last_47 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_47 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 47.
proof. by rewrite /states_47 /final_state /=. qed.

lemma leaf_47_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 47) (states_47 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 0 3542485
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_1_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 32 3542485 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 2 1 5717039
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_2_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 32 40 5717039 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 5 1 6279007
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_5_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 40 44 6279007 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 11 1 3815725
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_11_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 44 46 3815725 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 23 1 3759465
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_23_1.
have Efinal : edge_contract 8380417 2 1 46 47 3759465
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 46 47 3759465
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 47 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_47 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 46 47 3759465 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 47).
have T7 := trace_cons_intro 8380417 1 (2,1,3759465) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46) (slice (SourceRefinement_MLDSAAdapter.observe out) 47) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3815725) [(2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46) [slice (SourceRefinement_MLDSAAdapter.observe out) 47] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6279007) [(2,2,3815725); (2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 47] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5717039) [(2,4,6279007); (2,2,3815725); (2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 47] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3542485) [(2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 47] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 47] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 47] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,3542485); (2,8,5717039); (2,4,6279007); (2,2,3815725); (2,1,3759465)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 40; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 44; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 46; slice (SourceRefinement_MLDSAAdapter.observe out) 47] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_47 /states_47 /=.
qed.

(* CONTROL: LEAF_COORDINATE_47 *)
lemma leaf_47_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (47+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 47 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 47)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 47) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 47) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 47 SourceRefinement_MLDSAAdapter.leaf_index_47.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_47_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_47 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_47 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 47) 256 (SplitTree_MLDSAData.path 47)
    (states_47 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 47) 256
  (SplitTree_MLDSAData.path 47) (states_47 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_48 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe out) 48].

lemma path_shape_48 : SplitTree_MLDSAData.path 48 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,6695264)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_48 /=. qed.

lemma states_first_48 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_48 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_48 /first_state /slice /=. qed.

lemma states_last_48 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_48 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 48.
proof. by rewrite /states_48 /final_state /=. qed.

lemma leaf_48_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 48) (states_48 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 0 3704823
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_6_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 48 3704823 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 12 0 2811291
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_12_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 48 48 2811291 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 24 0 6695264
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_24_0.
have Efinal : edge_contract 8380417 2 1 48 48 6695264
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 48 48 6695264
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 48 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_48 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 48 48 6695264 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 48).
have T7 := trace_cons_intro 8380417 1 (2,1,6695264) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48) (slice (SourceRefinement_MLDSAAdapter.observe out) 48) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2811291) [(2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48) [slice (SourceRefinement_MLDSAAdapter.observe out) 48] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3704823) [(2,2,2811291); (2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 48] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,3704823); (2,2,2811291); (2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 48] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 48] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 48] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 48] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,6695264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 48] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_48 /states_48 /=.
qed.

(* CONTROL: LEAF_COORDINATE_48 *)
lemma leaf_48_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (48+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 48 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 48)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 48) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 48) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 48 SourceRefinement_MLDSAAdapter.leaf_index_48.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_48_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_48 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_48 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 48) 256 (SplitTree_MLDSAData.path 48)
    (states_48 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 48) 256
  (SplitTree_MLDSAData.path 48) (states_48 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_49 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe out) 49].

lemma path_shape_49 : SplitTree_MLDSAData.path 49 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,1685153)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_49 /=. qed.

lemma states_first_49 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_49 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_49 /first_state /slice /=. qed.

lemma states_last_49 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_49 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 49.
proof. by rewrite /states_49 /final_state /=. qed.

lemma leaf_49_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 49) (states_49 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 0 3704823
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_6_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 48 3704823 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 12 0 2811291
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_12_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 48 48 2811291 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 24 1 1685153
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_24_1.
have Efinal : edge_contract 8380417 2 1 48 49 1685153
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 48 49 1685153
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 49 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_49 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 48 49 1685153 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 49).
have T7 := trace_cons_intro 8380417 1 (2,1,1685153) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48) (slice (SourceRefinement_MLDSAAdapter.observe out) 49) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2811291) [(2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48) [slice (SourceRefinement_MLDSAAdapter.observe out) 49] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3704823) [(2,2,2811291); (2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 49] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,3704823); (2,2,2811291); (2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 49] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 49] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 49] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 49] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,2811291); (2,1,1685153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 48; slice (SourceRefinement_MLDSAAdapter.observe out) 49] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_49 /states_49 /=.
qed.

(* CONTROL: LEAF_COORDINATE_49 *)
lemma leaf_49_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (49+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 49 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 49)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 49) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 49) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 49 SourceRefinement_MLDSAAdapter.leaf_index_49.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_49_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_49 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_49 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 49) 256 (SplitTree_MLDSAData.path 49)
    (states_49 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 49) 256
  (SplitTree_MLDSAData.path 49) (states_49 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_50 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50;
   slice (SourceRefinement_MLDSAAdapter.observe out) 50].

lemma path_shape_50 : SplitTree_MLDSAData.path 50 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,4969849)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_50 /=. qed.

lemma states_first_50 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_50 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_50 /first_state /slice /=. qed.

lemma states_last_50 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_50 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 50.
proof. by rewrite /states_50 /final_state /=. qed.

lemma leaf_50_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 50) (states_50 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 0 3704823
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_6_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 48 3704823 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 12 1 5569126
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_12_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 48 50 5569126 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 25 0 4969849
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_25_0.
have Efinal : edge_contract 8380417 2 1 50 50 4969849
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 50 50 4969849
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 50 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_50 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 50 50 4969849 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 50).
have T7 := trace_cons_intro 8380417 1 (2,1,4969849) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50) (slice (SourceRefinement_MLDSAAdapter.observe out) 50) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5569126) [(2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50) [slice (SourceRefinement_MLDSAAdapter.observe out) 50] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3704823) [(2,2,5569126); (2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 50] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,3704823); (2,2,5569126); (2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 50] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 50] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 50] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 50] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,4969849)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 50] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_50 /states_50 /=.
qed.

(* CONTROL: LEAF_COORDINATE_50 *)
lemma leaf_50_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (50+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 50 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 50)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 50) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 50) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 50 SourceRefinement_MLDSAAdapter.leaf_index_50.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_50_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_50 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_50 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 50) 256 (SplitTree_MLDSAData.path 50)
    (states_50 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 50) 256
  (SplitTree_MLDSAData.path 50) (states_50 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_51 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50;
   slice (SourceRefinement_MLDSAAdapter.observe out) 51].

lemma path_shape_51 : SplitTree_MLDSAData.path 51 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,3410568)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_51 /=. qed.

lemma states_first_51 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_51 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_51 /first_state /slice /=. qed.

lemma states_last_51 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_51 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 51.
proof. by rewrite /states_51 /final_state /=. qed.

lemma leaf_51_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 51) (states_51 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 0 3704823
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_6_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 48 3704823 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 12 1 5569126
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_12_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 48 50 5569126 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 25 1 3410568
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_25_1.
have Efinal : edge_contract 8380417 2 1 50 51 3410568
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 50 51 3410568
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 51 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_51 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 50 51 3410568 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 51).
have T7 := trace_cons_intro 8380417 1 (2,1,3410568) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50) (slice (SourceRefinement_MLDSAAdapter.observe out) 51) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5569126) [(2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50) [slice (SourceRefinement_MLDSAAdapter.observe out) 51] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3704823) [(2,2,5569126); (2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 51] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,3704823); (2,2,5569126); (2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 51] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 51] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 51] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 51] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,3704823); (2,2,5569126); (2,1,3410568)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 50; slice (SourceRefinement_MLDSAAdapter.observe out) 51] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_51 /states_51 /=.
qed.

(* CONTROL: LEAF_COORDINATE_51 *)
lemma leaf_51_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (51+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 51 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 51)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 51) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 51) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 51 SourceRefinement_MLDSAAdapter.leaf_index_51.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_51_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_51 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_51 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 51) 256 (SplitTree_MLDSAData.path 51)
    (states_51 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 51) 256
  (SplitTree_MLDSAData.path 51) (states_51 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_52 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52;
   slice (SourceRefinement_MLDSAAdapter.observe out) 52].

lemma path_shape_52 : SplitTree_MLDSAData.path 52 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,2678278)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_52 /=. qed.

lemma states_first_52 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_52 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_52 /first_state /slice /=. qed.

lemma states_last_52 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_52 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 52.
proof. by rewrite /states_52 /final_state /=. qed.

lemma leaf_52_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 52) (states_52 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 1 4675594
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_6_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 52 4675594 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 13 0 5396636
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_13_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 52 52 5396636 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 26 0 2678278
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_26_0.
have Efinal : edge_contract 8380417 2 1 52 52 2678278
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 52 52 2678278
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 52 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_52 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 52 52 2678278 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 52).
have T7 := trace_cons_intro 8380417 1 (2,1,2678278) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52) (slice (SourceRefinement_MLDSAAdapter.observe out) 52) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5396636) [(2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52) [slice (SourceRefinement_MLDSAAdapter.observe out) 52] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4675594) [(2,2,5396636); (2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 52] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,4675594); (2,2,5396636); (2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 52] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 52] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 52] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 52] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,2678278)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 52] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_52 /states_52 /=.
qed.

(* CONTROL: LEAF_COORDINATE_52 *)
lemma leaf_52_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (52+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 52 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 52)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 52) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 52) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 52 SourceRefinement_MLDSAAdapter.leaf_index_52.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_52_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_52 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_52 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 52) 256 (SplitTree_MLDSAData.path 52)
    (states_52 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 52) 256
  (SplitTree_MLDSAData.path 52) (states_52 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_53 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52;
   slice (SourceRefinement_MLDSAAdapter.observe out) 53].

lemma path_shape_53 : SplitTree_MLDSAData.path 53 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,5702139)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_53 /=. qed.

lemma states_first_53 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_53 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_53 /first_state /slice /=. qed.

lemma states_last_53 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_53 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 53.
proof. by rewrite /states_53 /final_state /=. qed.

lemma leaf_53_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 53) (states_53 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 1 4675594
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_6_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 52 4675594 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 13 0 5396636
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_13_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 52 52 5396636 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 26 1 5702139
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_26_1.
have Efinal : edge_contract 8380417 2 1 52 53 5702139
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 52 53 5702139
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 53 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_53 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 52 53 5702139 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 53).
have T7 := trace_cons_intro 8380417 1 (2,1,5702139) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52) (slice (SourceRefinement_MLDSAAdapter.observe out) 53) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5396636) [(2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52) [slice (SourceRefinement_MLDSAAdapter.observe out) 53] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4675594) [(2,2,5396636); (2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 53] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,4675594); (2,2,5396636); (2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 53] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 53] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 53] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 53] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,5396636); (2,1,5702139)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 52; slice (SourceRefinement_MLDSAAdapter.observe out) 53] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_53 /states_53 /=.
qed.

(* CONTROL: LEAF_COORDINATE_53 *)
lemma leaf_53_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (53+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 53 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 53)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 53) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 53) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 53 SourceRefinement_MLDSAAdapter.leaf_index_53.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_53_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_53 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_53 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 53) 256 (SplitTree_MLDSAData.path 53)
    (states_53 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 53) 256
  (SplitTree_MLDSAData.path 53) (states_53 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_54 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54;
   slice (SourceRefinement_MLDSAAdapter.observe out) 54].

lemma path_shape_54 : SplitTree_MLDSAData.path 54 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,4611469)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_54 /=. qed.

lemma states_first_54 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_54 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_54 /first_state /slice /=. qed.

lemma states_last_54 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_54 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 54.
proof. by rewrite /states_54 /final_state /=. qed.

lemma leaf_54_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 54) (states_54 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 1 4675594
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_6_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 52 4675594 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 13 1 2983781
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_13_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 52 54 2983781 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 27 0 4611469
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_27_0.
have Efinal : edge_contract 8380417 2 1 54 54 4611469
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 54 54 4611469
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 54 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_54 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 54 54 4611469 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 54).
have T7 := trace_cons_intro 8380417 1 (2,1,4611469) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54) (slice (SourceRefinement_MLDSAAdapter.observe out) 54) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2983781) [(2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54) [slice (SourceRefinement_MLDSAAdapter.observe out) 54] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4675594) [(2,2,2983781); (2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 54] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,4675594); (2,2,2983781); (2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 54] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 54] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 54] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 54] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,4611469)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 54] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_54 /states_54 /=.
qed.

(* CONTROL: LEAF_COORDINATE_54 *)
lemma leaf_54_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (54+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 54 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 54)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 54) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 54) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 54 SourceRefinement_MLDSAAdapter.leaf_index_54.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_54_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_54 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_54 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 54) 256 (SplitTree_MLDSAData.path 54)
    (states_54 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 54) 256
  (SplitTree_MLDSAData.path 54) (states_54 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_55 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54;
   slice (SourceRefinement_MLDSAAdapter.observe out) 55].

lemma path_shape_55 : SplitTree_MLDSAData.path 55 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,3768948)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_55 /=. qed.

lemma states_first_55 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_55 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_55 /first_state /slice /=. qed.

lemma states_last_55 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_55 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 55.
proof. by rewrite /states_55 /final_state /=. qed.

lemma leaf_55_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 55) (states_55 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 0 6705802
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_3_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 48 6705802 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 6 1 4675594
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_6_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 48 52 4675594 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 13 1 2983781
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_13_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 52 54 2983781 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 27 1 3768948
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_27_1.
have Efinal : edge_contract 8380417 2 1 54 55 3768948
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 54 55 3768948
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 55 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_55 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 54 55 3768948 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 55).
have T7 := trace_cons_intro 8380417 1 (2,1,3768948) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54) (slice (SourceRefinement_MLDSAAdapter.observe out) 55) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2983781) [(2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54) [slice (SourceRefinement_MLDSAAdapter.observe out) 55] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4675594) [(2,2,2983781); (2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 55] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6705802) [(2,4,4675594); (2,2,2983781); (2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 55] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 55] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 55] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 55] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,6705802); (2,4,4675594); (2,2,2983781); (2,1,3768948)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 52; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 54; slice (SourceRefinement_MLDSAAdapter.observe out) 55] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_55 /states_55 /=.
qed.

(* CONTROL: LEAF_COORDINATE_55 *)
lemma leaf_55_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (55+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 55 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 55)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 55) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 55) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 55 SourceRefinement_MLDSAAdapter.leaf_index_55.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_55_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_55 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_55 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 55) 256 (SplitTree_MLDSAData.path 55)
    (states_55 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 55) 256
  (SplitTree_MLDSAData.path 55) (states_55 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_56 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe out) 56].

lemma path_shape_56 : SplitTree_MLDSAData.path 56 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,4829411)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_56 /=. qed.

lemma states_first_56 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_56 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_56 /first_state /slice /=. qed.

lemma states_last_56 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_56 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 56.
proof. by rewrite /states_56 /final_state /=. qed.

lemma leaf_56_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 56) (states_56 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 0 1159875
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_7_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 56 1159875 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 14 0 7270901
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_14_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 56 56 7270901 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 28 0 4829411
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_28_0.
have Efinal : edge_contract 8380417 2 1 56 56 4829411
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 56 56 4829411
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 56 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_56 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 56 56 4829411 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 56).
have T7 := trace_cons_intro 8380417 1 (2,1,4829411) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56) (slice (SourceRefinement_MLDSAAdapter.observe out) 56) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7270901) [(2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56) [slice (SourceRefinement_MLDSAAdapter.observe out) 56] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1159875) [(2,2,7270901); (2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 56] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,1159875); (2,2,7270901); (2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 56] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 56] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 56] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 56] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,4829411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 56] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_56 /states_56 /=.
qed.

(* CONTROL: LEAF_COORDINATE_56 *)
lemma leaf_56_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (56+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 56 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 56)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 56) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 56) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 56 SourceRefinement_MLDSAAdapter.leaf_index_56.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_56_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_56 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_56 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 56) 256 (SplitTree_MLDSAData.path 56)
    (states_56 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 56) 256
  (SplitTree_MLDSAData.path 56) (states_56 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_57 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe out) 57].

lemma path_shape_57 : SplitTree_MLDSAData.path 57 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,3551006)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_57 /=. qed.

lemma states_first_57 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_57 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_57 /first_state /slice /=. qed.

lemma states_last_57 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_57 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 57.
proof. by rewrite /states_57 /final_state /=. qed.

lemma leaf_57_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 57) (states_57 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 0 1159875
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_7_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 56 1159875 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 14 0 7270901
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_14_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 56 56 7270901 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 28 1 3551006
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_28_1.
have Efinal : edge_contract 8380417 2 1 56 57 3551006
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 56 57 3551006
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 57 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_57 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 56 57 3551006 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 57).
have T7 := trace_cons_intro 8380417 1 (2,1,3551006) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56) (slice (SourceRefinement_MLDSAAdapter.observe out) 57) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7270901) [(2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56) [slice (SourceRefinement_MLDSAAdapter.observe out) 57] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1159875) [(2,2,7270901); (2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 57] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,1159875); (2,2,7270901); (2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 57] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 57] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 57] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 57] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,7270901); (2,1,3551006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 56; slice (SourceRefinement_MLDSAAdapter.observe out) 57] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_57 /states_57 /=.
qed.

(* CONTROL: LEAF_COORDINATE_57 *)
lemma leaf_57_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (57+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 57 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 57)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 57) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 57) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 57 SourceRefinement_MLDSAAdapter.leaf_index_57.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_57_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_57 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_57 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 57) 256 (SplitTree_MLDSAData.path 57)
    (states_57 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 57) 256
  (SplitTree_MLDSAData.path 57) (states_57 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_58 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58;
   slice (SourceRefinement_MLDSAAdapter.observe out) 58].

lemma path_shape_58 : SplitTree_MLDSAData.path 58 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,635956)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_58 /=. qed.

lemma states_first_58 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_58 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_58 /first_state /slice /=. qed.

lemma states_last_58 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_58 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 58.
proof. by rewrite /states_58 /final_state /=. qed.

lemma leaf_58_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 58) (states_58 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 0 1159875
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_7_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 56 1159875 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 14 1 1109516
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_14_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 56 58 1109516 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 29 0 635956
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_29_0.
have Efinal : edge_contract 8380417 2 1 58 58 635956
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 58 58 635956
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 58 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_58 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 58 58 635956 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 58).
have T7 := trace_cons_intro 8380417 1 (2,1,635956) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58) (slice (SourceRefinement_MLDSAAdapter.observe out) 58) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1109516) [(2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58) [slice (SourceRefinement_MLDSAAdapter.observe out) 58] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1159875) [(2,2,1109516); (2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 58] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,1159875); (2,2,1109516); (2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 58] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 58] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 58] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 58] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,635956)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 58] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_58 /states_58 /=.
qed.

(* CONTROL: LEAF_COORDINATE_58 *)
lemma leaf_58_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (58+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 58 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 58)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 58) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 58) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 58 SourceRefinement_MLDSAAdapter.leaf_index_58.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_58_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_58 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_58 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 58) 256 (SplitTree_MLDSAData.path 58)
    (states_58 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 58) 256
  (SplitTree_MLDSAData.path 58) (states_58 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_59 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58;
   slice (SourceRefinement_MLDSAAdapter.observe out) 59].

lemma path_shape_59 : SplitTree_MLDSAData.path 59 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,7744461)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_59 /=. qed.

lemma states_first_59 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_59 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_59 /first_state /slice /=. qed.

lemma states_last_59 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_59 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 59.
proof. by rewrite /states_59 /final_state /=. qed.

lemma leaf_59_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 59) (states_59 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 0 1159875
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_7_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 56 1159875 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 14 1 1109516
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_14_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 56 58 1109516 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 29 1 7744461
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_29_1.
have Efinal : edge_contract 8380417 2 1 58 59 7744461
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 58 59 7744461
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 59 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_59 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 58 59 7744461 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 59).
have T7 := trace_cons_intro 8380417 1 (2,1,7744461) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58) (slice (SourceRefinement_MLDSAAdapter.observe out) 59) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1109516) [(2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58) [slice (SourceRefinement_MLDSAAdapter.observe out) 59] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1159875) [(2,2,1109516); (2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 59] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,1159875); (2,2,1109516); (2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 59] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 59] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 59] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 59] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,1159875); (2,2,1109516); (2,1,7744461)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 58; slice (SourceRefinement_MLDSAAdapter.observe out) 59] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_59 /states_59 /=.
qed.

(* CONTROL: LEAF_COORDINATE_59 *)
lemma leaf_59_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (59+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 59 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 59)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 59) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 59) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 59 SourceRefinement_MLDSAAdapter.leaf_index_59.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_59_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_59 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_59 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 59) 256 (SplitTree_MLDSAData.path 59)
    (states_59 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 59) 256
  (SplitTree_MLDSAData.path 59) (states_59 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_60 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60;
   slice (SourceRefinement_MLDSAAdapter.observe out) 60].

lemma path_shape_60 : SplitTree_MLDSAData.path 60 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,8129971)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_60 /=. qed.

lemma states_first_60 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_60 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_60 /first_state /slice /=. qed.

lemma states_last_60 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_60 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 60.
proof. by rewrite /states_60 /final_state /=. qed.

lemma leaf_60_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 60) (states_60 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 1 7220542
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_7_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 60 7220542 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 15 0 4158088
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_15_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 60 60 4158088 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 30 0 8129971
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_30_0.
have Efinal : edge_contract 8380417 2 1 60 60 8129971
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 60 60 8129971
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 60 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_60 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 60 60 8129971 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 60).
have T7 := trace_cons_intro 8380417 1 (2,1,8129971) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60) (slice (SourceRefinement_MLDSAAdapter.observe out) 60) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4158088) [(2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60) [slice (SourceRefinement_MLDSAAdapter.observe out) 60] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7220542) [(2,2,4158088); (2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 60] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,7220542); (2,2,4158088); (2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 60] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 60] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 60] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 60] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,8129971)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 60] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_60 /states_60 /=.
qed.

(* CONTROL: LEAF_COORDINATE_60 *)
lemma leaf_60_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (60+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 60 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 60)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 60) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 60) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 60 SourceRefinement_MLDSAAdapter.leaf_index_60.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_60_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_60 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_60 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 60) 256 (SplitTree_MLDSAData.path 60)
    (states_60 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 60) 256
  (SplitTree_MLDSAData.path 60) (states_60 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_61 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60;
   slice (SourceRefinement_MLDSAAdapter.observe out) 61].

lemma path_shape_61 : SplitTree_MLDSAData.path 61 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,250446)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_61 /=. qed.

lemma states_first_61 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_61 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_61 /first_state /slice /=. qed.

lemma states_last_61 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_61 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 61.
proof. by rewrite /states_61 /final_state /=. qed.

lemma leaf_61_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 61) (states_61 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 1 7220542
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_7_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 60 7220542 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 15 0 4158088
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_15_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 60 60 4158088 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 30 1 250446
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_30_1.
have Efinal : edge_contract 8380417 2 1 60 61 250446
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 60 61 250446
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 61 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_61 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 60 61 250446 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 61).
have T7 := trace_cons_intro 8380417 1 (2,1,250446) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60) (slice (SourceRefinement_MLDSAAdapter.observe out) 61) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4158088) [(2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60) [slice (SourceRefinement_MLDSAAdapter.observe out) 61] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7220542) [(2,2,4158088); (2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 61] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,7220542); (2,2,4158088); (2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 61] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 61] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 61] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 61] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4158088); (2,1,250446)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 60; slice (SourceRefinement_MLDSAAdapter.observe out) 61] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_61 /states_61 /=.
qed.

(* CONTROL: LEAF_COORDINATE_61 *)
lemma leaf_61_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (61+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 61 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 61)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 61) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 61) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 61 SourceRefinement_MLDSAAdapter.leaf_index_61.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_61_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_61 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_61 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 61) 256 (SplitTree_MLDSAData.path 61)
    (states_61 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 61) 256
  (SplitTree_MLDSAData.path 61) (states_61 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_62 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62;
   slice (SourceRefinement_MLDSAAdapter.observe out) 62].

lemma path_shape_62 : SplitTree_MLDSAData.path 62 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,5925040)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_62 /=. qed.

lemma states_first_62 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_62 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_62 /first_state /slice /=. qed.

lemma states_last_62 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_62 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 62.
proof. by rewrite /states_62 /final_state /=. qed.

lemma leaf_62_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 62) (states_62 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 1 7220542
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_7_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 60 7220542 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 15 1 4222329
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_15_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 60 62 4222329 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 31 0 5925040
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_31_0.
have Efinal : edge_contract 8380417 2 1 62 62 5925040
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 62 62 5925040
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 62 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_62 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 62 62 5925040 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 62).
have T7 := trace_cons_intro 8380417 1 (2,1,5925040) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62) (slice (SourceRefinement_MLDSAAdapter.observe out) 62) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4222329) [(2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62) [slice (SourceRefinement_MLDSAAdapter.observe out) 62] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7220542) [(2,2,4222329); (2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 62] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,7220542); (2,2,4222329); (2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 62] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 62] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 62] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 62] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,5925040)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 62] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_62 /states_62 /=.
qed.

(* CONTROL: LEAF_COORDINATE_62 *)
lemma leaf_62_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (62+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 62 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 62)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 62) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 62) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 62 SourceRefinement_MLDSAAdapter.leaf_index_62.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_62_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_62 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_62 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 62) 256 (SplitTree_MLDSAData.path 62)
    (states_62 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 62) 256
  (SplitTree_MLDSAData.path 62) (states_62 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_63 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62;
   slice (SourceRefinement_MLDSAAdapter.observe out) 63].

lemma path_shape_63 : SplitTree_MLDSAData.path 63 = [(2,128,4808194); (2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,2455377)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_63 /=. qed.

lemma states_first_63 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_63 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_63 /first_state /slice /=. qed.

lemma states_last_63 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_63 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 63.
proof. by rewrite /states_63 /final_state /=. qed.

lemma leaf_63_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 63) (states_63 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 0 1 3201494
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_0_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 0 32 3201494 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 1 1 4837932
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_1_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 32 48 4837932 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 3 1 1674615
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_3_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 48 56 1674615 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 7 1 7220542
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_7_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 56 60 7220542 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 15 1 4222329
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_15_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 60 62 4222329 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 31 1 2455377
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_31_1.
have Efinal : edge_contract 8380417 2 1 62 63 2455377
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 62 63 2455377
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 63 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_63 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 62 63 2455377 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 63).
have T7 := trace_cons_intro 8380417 1 (2,1,2455377) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62) (slice (SourceRefinement_MLDSAAdapter.observe out) 63) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4222329) [(2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62) [slice (SourceRefinement_MLDSAAdapter.observe out) 63] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7220542) [(2,2,4222329); (2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 63] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1674615) [(2,4,7220542); (2,2,4222329); (2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 63] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4837932) [(2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 63] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,3201494) [(2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 63] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3765607) [(2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 63] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,3765607); (2,32,3201494); (2,16,4837932); (2,8,1674615); (2,4,7220542); (2,2,4222329); (2,1,2455377)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 0; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 32; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 48; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 56; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 60; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 62; slice (SourceRefinement_MLDSAAdapter.observe out) 63] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_63 /states_63 /=.
qed.

(* CONTROL: LEAF_COORDINATE_63 *)
lemma leaf_63_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (63+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 63 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 63)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 63) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 63) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 63 SourceRefinement_MLDSAAdapter.leaf_index_63.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_63_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_63 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_63 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 63) 256 (SplitTree_MLDSAData.path 63)
    (states_63 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 63) 256
  (SplitTree_MLDSAData.path 63) (states_63 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_32_64_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 32<=k<64 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=32) => E32.
+ rewrite E32 /=; exact (leaf_32_refinement ap out trace Hrelation).
case (k=33) => E33.
+ rewrite E33 /=; exact (leaf_33_refinement ap out trace Hrelation).
case (k=34) => E34.
+ rewrite E34 /=; exact (leaf_34_refinement ap out trace Hrelation).
case (k=35) => E35.
+ rewrite E35 /=; exact (leaf_35_refinement ap out trace Hrelation).
case (k=36) => E36.
+ rewrite E36 /=; exact (leaf_36_refinement ap out trace Hrelation).
case (k=37) => E37.
+ rewrite E37 /=; exact (leaf_37_refinement ap out trace Hrelation).
case (k=38) => E38.
+ rewrite E38 /=; exact (leaf_38_refinement ap out trace Hrelation).
case (k=39) => E39.
+ rewrite E39 /=; exact (leaf_39_refinement ap out trace Hrelation).
case (k=40) => E40.
+ rewrite E40 /=; exact (leaf_40_refinement ap out trace Hrelation).
case (k=41) => E41.
+ rewrite E41 /=; exact (leaf_41_refinement ap out trace Hrelation).
case (k=42) => E42.
+ rewrite E42 /=; exact (leaf_42_refinement ap out trace Hrelation).
case (k=43) => E43.
+ rewrite E43 /=; exact (leaf_43_refinement ap out trace Hrelation).
case (k=44) => E44.
+ rewrite E44 /=; exact (leaf_44_refinement ap out trace Hrelation).
case (k=45) => E45.
+ rewrite E45 /=; exact (leaf_45_refinement ap out trace Hrelation).
case (k=46) => E46.
+ rewrite E46 /=; exact (leaf_46_refinement ap out trace Hrelation).
case (k=47) => E47.
+ rewrite E47 /=; exact (leaf_47_refinement ap out trace Hrelation).
case (k=48) => E48.
+ rewrite E48 /=; exact (leaf_48_refinement ap out trace Hrelation).
case (k=49) => E49.
+ rewrite E49 /=; exact (leaf_49_refinement ap out trace Hrelation).
case (k=50) => E50.
+ rewrite E50 /=; exact (leaf_50_refinement ap out trace Hrelation).
case (k=51) => E51.
+ rewrite E51 /=; exact (leaf_51_refinement ap out trace Hrelation).
case (k=52) => E52.
+ rewrite E52 /=; exact (leaf_52_refinement ap out trace Hrelation).
case (k=53) => E53.
+ rewrite E53 /=; exact (leaf_53_refinement ap out trace Hrelation).
case (k=54) => E54.
+ rewrite E54 /=; exact (leaf_54_refinement ap out trace Hrelation).
case (k=55) => E55.
+ rewrite E55 /=; exact (leaf_55_refinement ap out trace Hrelation).
case (k=56) => E56.
+ rewrite E56 /=; exact (leaf_56_refinement ap out trace Hrelation).
case (k=57) => E57.
+ rewrite E57 /=; exact (leaf_57_refinement ap out trace Hrelation).
case (k=58) => E58.
+ rewrite E58 /=; exact (leaf_58_refinement ap out trace Hrelation).
case (k=59) => E59.
+ rewrite E59 /=; exact (leaf_59_refinement ap out trace Hrelation).
case (k=60) => E60.
+ rewrite E60 /=; exact (leaf_60_refinement ap out trace Hrelation).
case (k=61) => E61.
+ rewrite E61 /=; exact (leaf_61_refinement ap out trace Hrelation).
case (k=62) => E62.
+ rewrite E62 /=; exact (leaf_62_refinement ap out trace Hrelation).
have -> : k=63 by smt().
rewrite /=; exact (leaf_63_refinement ap out trace Hrelation).
qed.
