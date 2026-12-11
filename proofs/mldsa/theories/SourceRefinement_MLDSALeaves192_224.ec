require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_192 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe out) 192].

lemma path_shape_192 : SplitTree_MLDSAData.path 192 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,3994671)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_192 /=. qed.

lemma states_first_192 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_192 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_192 /first_state /slice /=. qed.

lemma states_last_192 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_192 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 192.
proof. by rewrite /states_192 /final_state /=. qed.

lemma leaf_192_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 192) (states_192 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 0 5483103
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_24_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 192 5483103 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 48 0 1356448
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_48 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_48_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 192 192 1356448 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 96 0 3994671
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_96 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_96_0.
have Efinal : edge_contract 8380417 2 1 192 192 3994671
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 192 192 3994671
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 192 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_192 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 192 192 3994671 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 192).
have T7 := trace_cons_intro 8380417 1 (2,1,3994671) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192) (slice (SourceRefinement_MLDSAAdapter.observe out) 192) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1356448) [(2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192) [slice (SourceRefinement_MLDSAAdapter.observe out) 192] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5483103) [(2,2,1356448); (2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 192] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,5483103); (2,2,1356448); (2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 192] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 192] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 192] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 192] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,3994671)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 192] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_192 /states_192 /=.
qed.

(* CONTROL: LEAF_COORDINATE_192 *)
lemma leaf_192_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (192+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 192 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 192)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 192) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 192) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 192 SourceRefinement_MLDSAAdapter.leaf_index_192.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_192_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_192 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_192 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 192) 256 (SplitTree_MLDSAData.path 192)
    (states_192 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 192) 256
  (SplitTree_MLDSAData.path 192) (states_192 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_193 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe out) 193].

lemma path_shape_193 : SplitTree_MLDSAData.path 193 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,4385746)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_193 /=. qed.

lemma states_first_193 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_193 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_193 /first_state /slice /=. qed.

lemma states_last_193 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_193 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 193.
proof. by rewrite /states_193 /final_state /=. qed.

lemma leaf_193_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 193) (states_193 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 0 5483103
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_24_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 192 5483103 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 48 0 1356448
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_48 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_48_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 192 192 1356448 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 96 1 4385746
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_96 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_96_1.
have Efinal : edge_contract 8380417 2 1 192 193 4385746
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 192 193 4385746
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 193 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_193 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 192 193 4385746 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 193).
have T7 := trace_cons_intro 8380417 1 (2,1,4385746) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192) (slice (SourceRefinement_MLDSAAdapter.observe out) 193) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1356448) [(2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192) [slice (SourceRefinement_MLDSAAdapter.observe out) 193] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5483103) [(2,2,1356448); (2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 193] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,5483103); (2,2,1356448); (2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 193] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 193] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 193] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 193] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,1356448); (2,1,4385746)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 192; slice (SourceRefinement_MLDSAAdapter.observe out) 193] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_193 /states_193 /=.
qed.

(* CONTROL: LEAF_COORDINATE_193 *)
lemma leaf_193_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (193+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 193 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 193)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 193) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 193) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 193 SourceRefinement_MLDSAAdapter.leaf_index_193.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_193_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_193 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_193 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 193) 256 (SplitTree_MLDSAData.path 193)
    (states_193 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 193) 256
  (SplitTree_MLDSAData.path 193) (states_193 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_194 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194;
   slice (SourceRefinement_MLDSAAdapter.observe out) 194].

lemma path_shape_194 : SplitTree_MLDSAData.path 194 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,8368538)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_194 /=. qed.

lemma states_first_194 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_194 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_194 /first_state /slice /=. qed.

lemma states_last_194 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_194 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 194.
proof. by rewrite /states_194 /final_state /=. qed.

lemma leaf_194_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 194) (states_194 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 0 5483103
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_24_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 192 5483103 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 48 1 7023969
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_48 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_48_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 192 194 7023969 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 97 0 8368538
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_97 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_97_0.
have Efinal : edge_contract 8380417 2 1 194 194 8368538
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 194 194 8368538
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 194 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_194 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 194 194 8368538 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 194).
have T7 := trace_cons_intro 8380417 1 (2,1,8368538) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194) (slice (SourceRefinement_MLDSAAdapter.observe out) 194) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7023969) [(2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194) [slice (SourceRefinement_MLDSAAdapter.observe out) 194] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5483103) [(2,2,7023969); (2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 194] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,5483103); (2,2,7023969); (2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 194] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 194] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 194] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 194] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,8368538)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 194] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_194 /states_194 /=.
qed.

(* CONTROL: LEAF_COORDINATE_194 *)
lemma leaf_194_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (194+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 194 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 194)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 194) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 194) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 194 SourceRefinement_MLDSAAdapter.leaf_index_194.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_194_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_194 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_194 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 194) 256 (SplitTree_MLDSAData.path 194)
    (states_194 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 194) 256
  (SplitTree_MLDSAData.path 194) (states_194 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_195 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194;
   slice (SourceRefinement_MLDSAAdapter.observe out) 195].

lemma path_shape_195 : SplitTree_MLDSAData.path 195 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,11879)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_195 /=. qed.

lemma states_first_195 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_195 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_195 /first_state /slice /=. qed.

lemma states_last_195 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_195 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 195.
proof. by rewrite /states_195 /final_state /=. qed.

lemma leaf_195_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 195) (states_195 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 0 5483103
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_24_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 192 5483103 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 48 1 7023969
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_48 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_48_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 192 194 7023969 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 97 1 11879
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_97 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_97_1.
have Efinal : edge_contract 8380417 2 1 194 195 11879
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 194 195 11879
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 195 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_195 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 194 195 11879 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 195).
have T7 := trace_cons_intro 8380417 1 (2,1,11879) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194) (slice (SourceRefinement_MLDSAAdapter.observe out) 195) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7023969) [(2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194) [slice (SourceRefinement_MLDSAAdapter.observe out) 195] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5483103) [(2,2,7023969); (2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 195] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,5483103); (2,2,7023969); (2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 195] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 195] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 195] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 195] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,5483103); (2,2,7023969); (2,1,11879)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 194; slice (SourceRefinement_MLDSAAdapter.observe out) 195] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_195 /states_195 /=.
qed.

(* CONTROL: LEAF_COORDINATE_195 *)
lemma leaf_195_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (195+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 195 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 195)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 195) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 195) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 195 SourceRefinement_MLDSAAdapter.leaf_index_195.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_195_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_195 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_195 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 195) 256 (SplitTree_MLDSAData.path 195)
    (states_195 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 195) 256
  (SplitTree_MLDSAData.path 195) (states_195 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_196 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196;
   slice (SourceRefinement_MLDSAAdapter.observe out) 196].

lemma path_shape_196 : SplitTree_MLDSAData.path 196 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,7009900)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_196 /=. qed.

lemma states_first_196 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_196 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_196 /first_state /slice /=. qed.

lemma states_last_196 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_196 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 196.
proof. by rewrite /states_196 /final_state /=. qed.

lemma leaf_196_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 196) (states_196 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 1 2897314
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_24_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 196 2897314 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 49 0 5604662
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_49 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_49_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 196 196 5604662 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 98 0 7009900
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_98 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_98_0.
have Efinal : edge_contract 8380417 2 1 196 196 7009900
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 196 196 7009900
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 196 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_196 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 196 196 7009900 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 196).
have T7 := trace_cons_intro 8380417 1 (2,1,7009900) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196) (slice (SourceRefinement_MLDSAAdapter.observe out) 196) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5604662) [(2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196) [slice (SourceRefinement_MLDSAAdapter.observe out) 196] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2897314) [(2,2,5604662); (2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 196] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,2897314); (2,2,5604662); (2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 196] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 196] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 196] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 196] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,7009900)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 196] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_196 /states_196 /=.
qed.

(* CONTROL: LEAF_COORDINATE_196 *)
lemma leaf_196_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (196+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 196 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 196)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 196) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 196) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 196 SourceRefinement_MLDSAAdapter.leaf_index_196.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_196_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_196 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_196 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 196) 256 (SplitTree_MLDSAData.path 196)
    (states_196 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 196) 256
  (SplitTree_MLDSAData.path 196) (states_196 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_197 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196;
   slice (SourceRefinement_MLDSAAdapter.observe out) 197].

lemma path_shape_197 : SplitTree_MLDSAData.path 197 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,1370517)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_197 /=. qed.

lemma states_first_197 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_197 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_197 /first_state /slice /=. qed.

lemma states_last_197 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_197 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 197.
proof. by rewrite /states_197 /final_state /=. qed.

lemma leaf_197_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 197) (states_197 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 1 2897314
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_24_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 196 2897314 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 49 0 5604662
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_49 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_49_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 196 196 5604662 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 98 1 1370517
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_98 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_98_1.
have Efinal : edge_contract 8380417 2 1 196 197 1370517
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 196 197 1370517
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 197 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_197 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 196 197 1370517 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 197).
have T7 := trace_cons_intro 8380417 1 (2,1,1370517) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196) (slice (SourceRefinement_MLDSAAdapter.observe out) 197) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5604662) [(2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196) [slice (SourceRefinement_MLDSAAdapter.observe out) 197] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2897314) [(2,2,5604662); (2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 197] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,2897314); (2,2,5604662); (2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 197] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 197] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 197] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 197] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,5604662); (2,1,1370517)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 196; slice (SourceRefinement_MLDSAAdapter.observe out) 197] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_197 /states_197 /=.
qed.

(* CONTROL: LEAF_COORDINATE_197 *)
lemma leaf_197_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (197+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 197 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 197)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 197) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 197) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 197 SourceRefinement_MLDSAAdapter.leaf_index_197.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_197_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_197 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_197 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 197) 256 (SplitTree_MLDSAData.path 197)
    (states_197 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 197) 256
  (SplitTree_MLDSAData.path 197) (states_197 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_198 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198;
   slice (SourceRefinement_MLDSAAdapter.observe out) 198].

lemma path_shape_198 : SplitTree_MLDSAData.path 198 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,3020393)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_198 /=. qed.

lemma states_first_198 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_198 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_198 /first_state /slice /=. qed.

lemma states_last_198 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_198 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 198.
proof. by rewrite /states_198 /final_state /=. qed.

lemma leaf_198_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 198) (states_198 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 1 2897314
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_24_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 196 2897314 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 49 1 2775755
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_49 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_49_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 196 198 2775755 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 99 0 3020393
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_99 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_99_0.
have Efinal : edge_contract 8380417 2 1 198 198 3020393
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 198 198 3020393
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 198 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_198 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 198 198 3020393 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 198).
have T7 := trace_cons_intro 8380417 1 (2,1,3020393) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198) (slice (SourceRefinement_MLDSAAdapter.observe out) 198) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2775755) [(2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198) [slice (SourceRefinement_MLDSAAdapter.observe out) 198] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2897314) [(2,2,2775755); (2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 198] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,2897314); (2,2,2775755); (2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 198] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 198] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 198] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 198] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,3020393)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 198] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_198 /states_198 /=.
qed.

(* CONTROL: LEAF_COORDINATE_198 *)
lemma leaf_198_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (198+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 198 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 198)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 198) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 198) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 198 SourceRefinement_MLDSAAdapter.leaf_index_198.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_198_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_198 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_198 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 198) 256 (SplitTree_MLDSAData.path 198)
    (states_198 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 198) 256
  (SplitTree_MLDSAData.path 198) (states_198 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_199 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198;
   slice (SourceRefinement_MLDSAAdapter.observe out) 199].

lemma path_shape_199 : SplitTree_MLDSAData.path 199 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,5360024)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_199 /=. qed.

lemma states_first_199 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_199 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_199 /first_state /slice /=. qed.

lemma states_last_199 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_199 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 199.
proof. by rewrite /states_199 /final_state /=. qed.

lemma leaf_199_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 199) (states_199 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 0 7737789
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_12_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 192 7737789 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 24 1 2897314
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_24_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 192 196 2897314 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 49 1 2775755
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_49 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_49_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 196 198 2775755 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 99 1 5360024
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_99 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_99_1.
have Efinal : edge_contract 8380417 2 1 198 199 5360024
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 198 199 5360024
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 199 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_199 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 198 199 5360024 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 199).
have T7 := trace_cons_intro 8380417 1 (2,1,5360024) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198) (slice (SourceRefinement_MLDSAAdapter.observe out) 199) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2775755) [(2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198) [slice (SourceRefinement_MLDSAAdapter.observe out) 199] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2897314) [(2,2,2775755); (2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 199] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7737789) [(2,4,2897314); (2,2,2775755); (2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 199] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 199] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 199] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 199] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,7737789); (2,4,2897314); (2,2,2775755); (2,1,5360024)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 196; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 198; slice (SourceRefinement_MLDSAAdapter.observe out) 199] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_199 /states_199 /=.
qed.

(* CONTROL: LEAF_COORDINATE_199 *)
lemma leaf_199_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (199+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 199 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 199)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 199) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 199) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 199 SourceRefinement_MLDSAAdapter.leaf_index_199.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_199_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_199 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_199 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 199) 256 (SplitTree_MLDSAData.path 199)
    (states_199 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 199) 256
  (SplitTree_MLDSAData.path 199) (states_199 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_200 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe out) 200].

lemma path_shape_200 : SplitTree_MLDSAData.path 200 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,3363542)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_200 /=. qed.

lemma states_first_200 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_200 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_200 /first_state /slice /=. qed.

lemma states_last_200 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_200 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 200.
proof. by rewrite /states_200 /final_state /=. qed.

lemma leaf_200_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 200) (states_200 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 0 3192354
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_25_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 200 3192354 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 50 0 2683270
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_50 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_50_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 200 200 2683270 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 100 0 3363542
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_100 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_100_0.
have Efinal : edge_contract 8380417 2 1 200 200 3363542
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 200 200 3363542
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 200 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_200 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 200 200 3363542 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 200).
have T7 := trace_cons_intro 8380417 1 (2,1,3363542) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200) (slice (SourceRefinement_MLDSAAdapter.observe out) 200) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2683270) [(2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200) [slice (SourceRefinement_MLDSAAdapter.observe out) 200] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3192354) [(2,2,2683270); (2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 200] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,3192354); (2,2,2683270); (2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 200] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 200] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 200] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 200] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,3363542)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 200] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_200 /states_200 /=.
qed.

(* CONTROL: LEAF_COORDINATE_200 *)
lemma leaf_200_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (200+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 200 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 200)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 200) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 200) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 200 SourceRefinement_MLDSAAdapter.leaf_index_200.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_200_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_200 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_200 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 200) 256 (SplitTree_MLDSAData.path 200)
    (states_200 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 200) 256
  (SplitTree_MLDSAData.path 200) (states_200 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_201 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe out) 201].

lemma path_shape_201 : SplitTree_MLDSAData.path 201 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,5016875)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_201 /=. qed.

lemma states_first_201 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_201 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_201 /first_state /slice /=. qed.

lemma states_last_201 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_201 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 201.
proof. by rewrite /states_201 /final_state /=. qed.

lemma leaf_201_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 201) (states_201 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 0 3192354
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_25_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 200 3192354 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 50 0 2683270
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_50 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_50_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 200 200 2683270 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 100 1 5016875
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_100 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_100_1.
have Efinal : edge_contract 8380417 2 1 200 201 5016875
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 200 201 5016875
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 201 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_201 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 200 201 5016875 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 201).
have T7 := trace_cons_intro 8380417 1 (2,1,5016875) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200) (slice (SourceRefinement_MLDSAAdapter.observe out) 201) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2683270) [(2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200) [slice (SourceRefinement_MLDSAAdapter.observe out) 201] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3192354) [(2,2,2683270); (2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 201] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,3192354); (2,2,2683270); (2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 201] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 201] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 201] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 201] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,2683270); (2,1,5016875)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 200; slice (SourceRefinement_MLDSAAdapter.observe out) 201] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_201 /states_201 /=.
qed.

(* CONTROL: LEAF_COORDINATE_201 *)
lemma leaf_201_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (201+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 201 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 201)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 201) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 201) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 201 SourceRefinement_MLDSAAdapter.leaf_index_201.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_201_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_201 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_201 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 201) 256 (SplitTree_MLDSAData.path 201)
    (states_201 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 201) 256
  (SplitTree_MLDSAData.path 201) (states_201 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_202 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202;
   slice (SourceRefinement_MLDSAAdapter.observe out) 202].

lemma path_shape_202 : SplitTree_MLDSAData.path 202 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,214880)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_202 /=. qed.

lemma states_first_202 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_202 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_202 /first_state /slice /=. qed.

lemma states_last_202 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_202 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 202.
proof. by rewrite /states_202 /final_state /=. qed.

lemma leaf_202_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 202) (states_202 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 0 3192354
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_25_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 200 3192354 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 50 1 5697147
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_50 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_50_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 200 202 5697147 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 101 0 214880
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_101 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_101_0.
have Efinal : edge_contract 8380417 2 1 202 202 214880
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 202 202 214880
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 202 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_202 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 202 202 214880 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 202).
have T7 := trace_cons_intro 8380417 1 (2,1,214880) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202) (slice (SourceRefinement_MLDSAAdapter.observe out) 202) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5697147) [(2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202) [slice (SourceRefinement_MLDSAAdapter.observe out) 202] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3192354) [(2,2,5697147); (2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 202] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,3192354); (2,2,5697147); (2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 202] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 202] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 202] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 202] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,214880)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 202] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_202 /states_202 /=.
qed.

(* CONTROL: LEAF_COORDINATE_202 *)
lemma leaf_202_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (202+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 202 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 202)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 202) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 202) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 202 SourceRefinement_MLDSAAdapter.leaf_index_202.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_202_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_202 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_202 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 202) 256 (SplitTree_MLDSAData.path 202)
    (states_202 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 202) 256
  (SplitTree_MLDSAData.path 202) (states_202 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_203 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202;
   slice (SourceRefinement_MLDSAAdapter.observe out) 203].

lemma path_shape_203 : SplitTree_MLDSAData.path 203 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,8165537)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_203 /=. qed.

lemma states_first_203 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_203 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_203 /first_state /slice /=. qed.

lemma states_last_203 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_203 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 203.
proof. by rewrite /states_203 /final_state /=. qed.

lemma leaf_203_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 203) (states_203 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 0 3192354
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_25_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 200 3192354 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 50 1 5697147
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_50 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_50_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 200 202 5697147 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 101 1 8165537
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_101 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_101_1.
have Efinal : edge_contract 8380417 2 1 202 203 8165537
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 202 203 8165537
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 203 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_203 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 202 203 8165537 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 203).
have T7 := trace_cons_intro 8380417 1 (2,1,8165537) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202) (slice (SourceRefinement_MLDSAAdapter.observe out) 203) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5697147) [(2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202) [slice (SourceRefinement_MLDSAAdapter.observe out) 203] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3192354) [(2,2,5697147); (2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 203] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,3192354); (2,2,5697147); (2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 203] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 203] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 203] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 203] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,3192354); (2,2,5697147); (2,1,8165537)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 202; slice (SourceRefinement_MLDSAAdapter.observe out) 203] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_203 /states_203 /=.
qed.

(* CONTROL: LEAF_COORDINATE_203 *)
lemma leaf_203_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (203+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 203 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 203)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 203) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 203) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 203 SourceRefinement_MLDSAAdapter.leaf_index_203.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_203_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_203 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_203 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 203) 256 (SplitTree_MLDSAData.path 203)
    (states_203 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 203) 256
  (SplitTree_MLDSAData.path 203) (states_203 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_204 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204;
   slice (SourceRefinement_MLDSAAdapter.observe out) 204].

lemma path_shape_204 : SplitTree_MLDSAData.path 204 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,545376)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_204 /=. qed.

lemma states_first_204 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_204 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_204 /first_state /slice /=. qed.

lemma states_last_204 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_204 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 204.
proof. by rewrite /states_204 /final_state /=. qed.

lemma leaf_204_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 204) (states_204 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 1 5188063
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_25_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 204 5188063 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 51 0 5601629
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_51 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_51_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 204 204 5601629 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 102 0 545376
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_102 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_102_0.
have Efinal : edge_contract 8380417 2 1 204 204 545376
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 204 204 545376
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 204 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_204 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 204 204 545376 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 204).
have T7 := trace_cons_intro 8380417 1 (2,1,545376) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204) (slice (SourceRefinement_MLDSAAdapter.observe out) 204) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5601629) [(2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204) [slice (SourceRefinement_MLDSAAdapter.observe out) 204] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5188063) [(2,2,5601629); (2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 204] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,5188063); (2,2,5601629); (2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 204] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 204] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 204] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 204] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,545376)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 204] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_204 /states_204 /=.
qed.

(* CONTROL: LEAF_COORDINATE_204 *)
lemma leaf_204_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (204+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 204 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 204)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 204) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 204) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 204 SourceRefinement_MLDSAAdapter.leaf_index_204.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_204_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_204 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_204 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 204) 256 (SplitTree_MLDSAData.path 204)
    (states_204 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 204) 256
  (SplitTree_MLDSAData.path 204) (states_204 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_205 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204;
   slice (SourceRefinement_MLDSAAdapter.observe out) 205].

lemma path_shape_205 : SplitTree_MLDSAData.path 205 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,7835041)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_205 /=. qed.

lemma states_first_205 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_205 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_205 /first_state /slice /=. qed.

lemma states_last_205 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_205 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 205.
proof. by rewrite /states_205 /final_state /=. qed.

lemma leaf_205_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 205) (states_205 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 1 5188063
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_25_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 204 5188063 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 51 0 5601629
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_51 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_51_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 204 204 5601629 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 102 1 7835041
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_102 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_102_1.
have Efinal : edge_contract 8380417 2 1 204 205 7835041
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 204 205 7835041
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 205 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_205 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 204 205 7835041 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 205).
have T7 := trace_cons_intro 8380417 1 (2,1,7835041) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204) (slice (SourceRefinement_MLDSAAdapter.observe out) 205) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5601629) [(2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204) [slice (SourceRefinement_MLDSAAdapter.observe out) 205] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5188063) [(2,2,5601629); (2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 205] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,5188063); (2,2,5601629); (2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 205] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 205] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 205] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 205] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,5601629); (2,1,7835041)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 204; slice (SourceRefinement_MLDSAAdapter.observe out) 205] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_205 /states_205 /=.
qed.

(* CONTROL: LEAF_COORDINATE_205 *)
lemma leaf_205_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (205+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 205 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 205)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 205) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 205) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 205 SourceRefinement_MLDSAAdapter.leaf_index_205.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_205_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_205 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_205 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 205) 256 (SplitTree_MLDSAData.path 205)
    (states_205 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 205) 256
  (SplitTree_MLDSAData.path 205) (states_205 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_206 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206;
   slice (SourceRefinement_MLDSAAdapter.observe out) 206].

lemma path_shape_206 : SplitTree_MLDSAData.path 206 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,7609976)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_206 /=. qed.

lemma states_first_206 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_206 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_206 /first_state /slice /=. qed.

lemma states_last_206 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_206 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 206.
proof. by rewrite /states_206 /final_state /=. qed.

lemma leaf_206_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 206) (states_206 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 1 5188063
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_25_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 204 5188063 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 51 1 2778788
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_51 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_51_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 204 206 2778788 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 103 0 7609976
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_103 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_103_0.
have Efinal : edge_contract 8380417 2 1 206 206 7609976
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 206 206 7609976
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 206 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_206 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 206 206 7609976 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 206).
have T7 := trace_cons_intro 8380417 1 (2,1,7609976) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206) (slice (SourceRefinement_MLDSAAdapter.observe out) 206) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2778788) [(2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206) [slice (SourceRefinement_MLDSAAdapter.observe out) 206] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5188063) [(2,2,2778788); (2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 206] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,5188063); (2,2,2778788); (2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 206] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 206] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 206] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 206] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,7609976)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 206] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_206 /states_206 /=.
qed.

(* CONTROL: LEAF_COORDINATE_206 *)
lemma leaf_206_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (206+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 206 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 206)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 206) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 206) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 206 SourceRefinement_MLDSAAdapter.leaf_index_206.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_206_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_206 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_206 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 206) 256 (SplitTree_MLDSAData.path 206)
    (states_206 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 206) 256
  (SplitTree_MLDSAData.path 206) (states_206 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_207 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206;
   slice (SourceRefinement_MLDSAAdapter.observe out) 207].

lemma path_shape_207 : SplitTree_MLDSAData.path 207 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,770441)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_207 /=. qed.

lemma states_first_207 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_207 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_207 /first_state /slice /=. qed.

lemma states_last_207 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_207 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 207.
proof. by rewrite /states_207 /final_state /=. qed.

lemma leaf_207_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 207) (states_207 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 0 557458
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_6_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 192 557458 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 12 1 642628
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_12_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 192 200 642628 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 25 1 5188063
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_25_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 200 204 5188063 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 51 1 2778788
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_51 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_51_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 204 206 2778788 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 103 1 770441
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_103 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_103_1.
have Efinal : edge_contract 8380417 2 1 206 207 770441
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 206 207 770441
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 207 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_207 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 206 207 770441 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 207).
have T7 := trace_cons_intro 8380417 1 (2,1,770441) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206) (slice (SourceRefinement_MLDSAAdapter.observe out) 207) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2778788) [(2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206) [slice (SourceRefinement_MLDSAAdapter.observe out) 207] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5188063) [(2,2,2778788); (2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 207] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,642628) [(2,4,5188063); (2,2,2778788); (2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 207] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,557458) [(2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 207] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 207] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 207] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,557458); (2,8,642628); (2,4,5188063); (2,2,2778788); (2,1,770441)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 200; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 204; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 206; slice (SourceRefinement_MLDSAAdapter.observe out) 207] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_207 /states_207 /=.
qed.

(* CONTROL: LEAF_COORDINATE_207 *)
lemma leaf_207_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (207+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 207 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 207)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 207) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 207) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 207 SourceRefinement_MLDSAAdapter.leaf_index_207.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_207_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_207 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_207 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 207) 256 (SplitTree_MLDSAData.path 207)
    (states_207 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 207) 256
  (SplitTree_MLDSAData.path 207) (states_207 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_208 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe out) 208].

lemma path_shape_208 : SplitTree_MLDSAData.path 208 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,3105558)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_208 /=. qed.

lemma states_first_208 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_208 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_208 /first_state /slice /=. qed.

lemma states_last_208 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_208 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 208.
proof. by rewrite /states_208 /final_state /=. qed.

lemma leaf_208_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 208) (states_208 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 0 556856
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_26_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 208 556856 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 52 0 4912752
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_52 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_52_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 208 208 4912752 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 104 0 3105558
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_104 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_104_0.
have Efinal : edge_contract 8380417 2 1 208 208 3105558
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 208 208 3105558
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 208 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_208 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 208 208 3105558 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 208).
have T7 := trace_cons_intro 8380417 1 (2,1,3105558) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208) (slice (SourceRefinement_MLDSAAdapter.observe out) 208) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4912752) [(2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208) [slice (SourceRefinement_MLDSAAdapter.observe out) 208] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,556856) [(2,2,4912752); (2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 208] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,556856); (2,2,4912752); (2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 208] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 208] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 208] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 208] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,3105558)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 208] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_208 /states_208 /=.
qed.

(* CONTROL: LEAF_COORDINATE_208 *)
lemma leaf_208_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (208+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 208 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 208)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 208) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 208) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 208 SourceRefinement_MLDSAAdapter.leaf_index_208.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_208_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_208 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_208 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 208) 256 (SplitTree_MLDSAData.path 208)
    (states_208 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 208) 256
  (SplitTree_MLDSAData.path 208) (states_208 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_209 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe out) 209].

lemma path_shape_209 : SplitTree_MLDSAData.path 209 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,5274859)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_209 /=. qed.

lemma states_first_209 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_209 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_209 /first_state /slice /=. qed.

lemma states_last_209 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_209 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 209.
proof. by rewrite /states_209 /final_state /=. qed.

lemma leaf_209_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 209) (states_209 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 0 556856
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_26_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 208 556856 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 52 0 4912752
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_52 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_52_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 208 208 4912752 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 104 1 5274859
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_104 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_104_1.
have Efinal : edge_contract 8380417 2 1 208 209 5274859
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 208 209 5274859
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 209 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_209 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 208 209 5274859 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 209).
have T7 := trace_cons_intro 8380417 1 (2,1,5274859) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208) (slice (SourceRefinement_MLDSAAdapter.observe out) 209) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4912752) [(2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208) [slice (SourceRefinement_MLDSAAdapter.observe out) 209] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,556856) [(2,2,4912752); (2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 209] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,556856); (2,2,4912752); (2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 209] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 209] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 209] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 209] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,4912752); (2,1,5274859)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 208; slice (SourceRefinement_MLDSAAdapter.observe out) 209] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_209 /states_209 /=.
qed.

(* CONTROL: LEAF_COORDINATE_209 *)
lemma leaf_209_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (209+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 209 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 209)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 209) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 209) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 209 SourceRefinement_MLDSAAdapter.leaf_index_209.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_209_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_209 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_209 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 209) 256 (SplitTree_MLDSAData.path 209)
    (states_209 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 209) 256
  (SplitTree_MLDSAData.path 209) (states_209 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_210 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210;
   slice (SourceRefinement_MLDSAAdapter.observe out) 210].

lemma path_shape_210 : SplitTree_MLDSAData.path 210 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,7277073)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_210 /=. qed.

lemma states_first_210 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_210 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_210 /first_state /slice /=. qed.

lemma states_last_210 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_210 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 210.
proof. by rewrite /states_210 /final_state /=. qed.

lemma leaf_210_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 210) (states_210 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 0 556856
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_26_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 208 556856 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 52 1 3467665
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_52 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_52_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 208 210 3467665 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 105 0 7277073
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_105 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_105_0.
have Efinal : edge_contract 8380417 2 1 210 210 7277073
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 210 210 7277073
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 210 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_210 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 210 210 7277073 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 210).
have T7 := trace_cons_intro 8380417 1 (2,1,7277073) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210) (slice (SourceRefinement_MLDSAAdapter.observe out) 210) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3467665) [(2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210) [slice (SourceRefinement_MLDSAAdapter.observe out) 210] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,556856) [(2,2,3467665); (2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 210] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,556856); (2,2,3467665); (2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 210] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 210] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 210] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 210] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,7277073)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 210] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_210 /states_210 /=.
qed.

(* CONTROL: LEAF_COORDINATE_210 *)
lemma leaf_210_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (210+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 210 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 210)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 210) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 210) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 210 SourceRefinement_MLDSAAdapter.leaf_index_210.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_210_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_210 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_210 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 210) 256 (SplitTree_MLDSAData.path 210)
    (states_210 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 210) 256
  (SplitTree_MLDSAData.path 210) (states_210 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_211 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210;
   slice (SourceRefinement_MLDSAAdapter.observe out) 211].

lemma path_shape_211 : SplitTree_MLDSAData.path 211 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,1103344)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_211 /=. qed.

lemma states_first_211 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_211 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_211 /first_state /slice /=. qed.

lemma states_last_211 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_211 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 211.
proof. by rewrite /states_211 /final_state /=. qed.

lemma leaf_211_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 211) (states_211 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 0 556856
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_26_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 208 556856 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 52 1 3467665
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_52 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_52_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 208 210 3467665 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 105 1 1103344
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_105 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_105_1.
have Efinal : edge_contract 8380417 2 1 210 211 1103344
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 210 211 1103344
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 211 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_211 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 210 211 1103344 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 211).
have T7 := trace_cons_intro 8380417 1 (2,1,1103344) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210) (slice (SourceRefinement_MLDSAAdapter.observe out) 211) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3467665) [(2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210) [slice (SourceRefinement_MLDSAAdapter.observe out) 211] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,556856) [(2,2,3467665); (2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 211] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,556856); (2,2,3467665); (2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 211] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 211] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 211] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 211] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,556856); (2,2,3467665); (2,1,1103344)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 210; slice (SourceRefinement_MLDSAAdapter.observe out) 211] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_211 /states_211 /=.
qed.

(* CONTROL: LEAF_COORDINATE_211 *)
lemma leaf_211_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (211+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 211 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 211)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 211) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 211) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 211 SourceRefinement_MLDSAAdapter.leaf_index_211.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_211_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_211 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_211 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 211) 256 (SplitTree_MLDSAData.path 211)
    (states_211 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 211) 256
  (SplitTree_MLDSAData.path 211) (states_211 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_212 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212;
   slice (SourceRefinement_MLDSAAdapter.observe out) 212].

lemma path_shape_212 : SplitTree_MLDSAData.path 212 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,508145)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_212 /=. qed.

lemma states_first_212 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_212 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_212 /first_state /slice /=. qed.

lemma states_last_212 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_212 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 212.
proof. by rewrite /states_212 /final_state /=. qed.

lemma leaf_212_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 212) (states_212 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 1 7823561
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_26_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 212 7823561 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 53 0 2312838
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_53 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_53_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 212 212 2312838 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 106 0 508145
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_106 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_106_0.
have Efinal : edge_contract 8380417 2 1 212 212 508145
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 212 212 508145
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 212 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_212 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 212 212 508145 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 212).
have T7 := trace_cons_intro 8380417 1 (2,1,508145) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212) (slice (SourceRefinement_MLDSAAdapter.observe out) 212) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2312838) [(2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212) [slice (SourceRefinement_MLDSAAdapter.observe out) 212] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7823561) [(2,2,2312838); (2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 212] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,7823561); (2,2,2312838); (2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 212] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 212] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 212] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 212] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,508145)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 212] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_212 /states_212 /=.
qed.

(* CONTROL: LEAF_COORDINATE_212 *)
lemma leaf_212_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (212+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 212 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 212)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 212) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 212) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 212 SourceRefinement_MLDSAAdapter.leaf_index_212.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_212_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_212 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_212 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 212) 256 (SplitTree_MLDSAData.path 212)
    (states_212 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 212) 256
  (SplitTree_MLDSAData.path 212) (states_212 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_213 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212;
   slice (SourceRefinement_MLDSAAdapter.observe out) 213].

lemma path_shape_213 : SplitTree_MLDSAData.path 213 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,7872272)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_213 /=. qed.

lemma states_first_213 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_213 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_213 /first_state /slice /=. qed.

lemma states_last_213 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_213 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 213.
proof. by rewrite /states_213 /final_state /=. qed.

lemma leaf_213_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 213) (states_213 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 1 7823561
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_26_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 212 7823561 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 53 0 2312838
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_53 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_53_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 212 212 2312838 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 106 1 7872272
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_106 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_106_1.
have Efinal : edge_contract 8380417 2 1 212 213 7872272
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 212 213 7872272
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 213 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_213 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 212 213 7872272 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 213).
have T7 := trace_cons_intro 8380417 1 (2,1,7872272) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212) (slice (SourceRefinement_MLDSAAdapter.observe out) 213) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2312838) [(2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212) [slice (SourceRefinement_MLDSAAdapter.observe out) 213] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7823561) [(2,2,2312838); (2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 213] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,7823561); (2,2,2312838); (2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 213] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 213] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 213] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 213] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,2312838); (2,1,7872272)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 212; slice (SourceRefinement_MLDSAAdapter.observe out) 213] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_213 /states_213 /=.
qed.

(* CONTROL: LEAF_COORDINATE_213 *)
lemma leaf_213_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (213+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 213 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 213)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 213) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 213) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 213 SourceRefinement_MLDSAAdapter.leaf_index_213.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_213_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_213 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_213 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 213) 256 (SplitTree_MLDSAData.path 213)
    (states_213 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 213) 256
  (SplitTree_MLDSAData.path 213) (states_213 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_214 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214;
   slice (SourceRefinement_MLDSAAdapter.observe out) 214].

lemma path_shape_214 : SplitTree_MLDSAData.path 214 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,7826699)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_214 /=. qed.

lemma states_first_214 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_214 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_214 /first_state /slice /=. qed.

lemma states_last_214 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_214 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 214.
proof. by rewrite /states_214 /final_state /=. qed.

lemma leaf_214_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 214) (states_214 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 1 7823561
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_26_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 212 7823561 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 53 1 6067579
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_53 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_53_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 212 214 6067579 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 107 0 7826699
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_107 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_107_0.
have Efinal : edge_contract 8380417 2 1 214 214 7826699
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 214 214 7826699
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 214 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_214 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 214 214 7826699 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 214).
have T7 := trace_cons_intro 8380417 1 (2,1,7826699) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214) (slice (SourceRefinement_MLDSAAdapter.observe out) 214) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6067579) [(2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214) [slice (SourceRefinement_MLDSAAdapter.observe out) 214] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7823561) [(2,2,6067579); (2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 214] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,7823561); (2,2,6067579); (2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 214] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 214] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 214] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 214] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,7826699)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 214] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_214 /states_214 /=.
qed.

(* CONTROL: LEAF_COORDINATE_214 *)
lemma leaf_214_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (214+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 214 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 214)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 214) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 214) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 214 SourceRefinement_MLDSAAdapter.leaf_index_214.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_214_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_214 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_214 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 214) 256 (SplitTree_MLDSAData.path 214)
    (states_214 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 214) 256
  (SplitTree_MLDSAData.path 214) (states_214 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_215 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214;
   slice (SourceRefinement_MLDSAAdapter.observe out) 215].

lemma path_shape_215 : SplitTree_MLDSAData.path 215 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,553718)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_215 /=. qed.

lemma states_first_215 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_215 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_215 /first_state /slice /=. qed.

lemma states_last_215 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_215 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 215.
proof. by rewrite /states_215 /final_state /=. qed.

lemma leaf_215_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 215) (states_215 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 0 4795319
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_13_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 208 4795319 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 26 1 7823561
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_26_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 208 212 7823561 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 53 1 6067579
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_53 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_53_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 212 214 6067579 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 107 1 553718
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_107 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_107_1.
have Efinal : edge_contract 8380417 2 1 214 215 553718
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 214 215 553718
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 215 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_215 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 214 215 553718 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 215).
have T7 := trace_cons_intro 8380417 1 (2,1,553718) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214) (slice (SourceRefinement_MLDSAAdapter.observe out) 215) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6067579) [(2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214) [slice (SourceRefinement_MLDSAAdapter.observe out) 215] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7823561) [(2,2,6067579); (2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 215] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4795319) [(2,4,7823561); (2,2,6067579); (2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 215] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 215] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 215] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 215] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,4795319); (2,4,7823561); (2,2,6067579); (2,1,553718)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 212; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 214; slice (SourceRefinement_MLDSAAdapter.observe out) 215] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_215 /states_215 /=.
qed.

(* CONTROL: LEAF_COORDINATE_215 *)
lemma leaf_215_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (215+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 215 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 215)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 215) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 215) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 215 SourceRefinement_MLDSAAdapter.leaf_index_215.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_215_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_215 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_215 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 215) 256 (SplitTree_MLDSAData.path 215)
    (states_215 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 215) 256
  (SplitTree_MLDSAData.path 215) (states_215 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_216 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe out) 216].

lemma path_shape_216 : SplitTree_MLDSAData.path 216 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,860144)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_216 /=. qed.

lemma states_first_216 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_216 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_216 /first_state /slice /=. qed.

lemma states_last_216 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_216 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 216.
proof. by rewrite /states_216 /final_state /=. qed.

lemma leaf_216_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 216) (states_216 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 0 3870317
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_27_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 216 3870317 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 54 0 7727142
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_54 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_54_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 216 216 7727142 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 108 0 860144
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_108 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_108_0.
have Efinal : edge_contract 8380417 2 1 216 216 860144
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 216 216 860144
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 216 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_216 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 216 216 860144 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 216).
have T7 := trace_cons_intro 8380417 1 (2,1,860144) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216) (slice (SourceRefinement_MLDSAAdapter.observe out) 216) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7727142) [(2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216) [slice (SourceRefinement_MLDSAAdapter.observe out) 216] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3870317) [(2,2,7727142); (2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 216] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,3870317); (2,2,7727142); (2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 216] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 216] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 216] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 216] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,860144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 216] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_216 /states_216 /=.
qed.

(* CONTROL: LEAF_COORDINATE_216 *)
lemma leaf_216_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (216+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 216 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 216)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 216) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 216) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 216 SourceRefinement_MLDSAAdapter.leaf_index_216.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_216_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_216 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_216 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 216) 256 (SplitTree_MLDSAData.path 216)
    (states_216 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 216) 256
  (SplitTree_MLDSAData.path 216) (states_216 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_217 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe out) 217].

lemma path_shape_217 : SplitTree_MLDSAData.path 217 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,7520273)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_217 /=. qed.

lemma states_first_217 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_217 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_217 /first_state /slice /=. qed.

lemma states_last_217 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_217 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 217.
proof. by rewrite /states_217 /final_state /=. qed.

lemma leaf_217_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 217) (states_217 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 0 3870317
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_27_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 216 3870317 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 54 0 7727142
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_54 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_54_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 216 216 7727142 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 108 1 7520273
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_108 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_108_1.
have Efinal : edge_contract 8380417 2 1 216 217 7520273
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 216 217 7520273
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 217 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_217 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 216 217 7520273 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 217).
have T7 := trace_cons_intro 8380417 1 (2,1,7520273) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216) (slice (SourceRefinement_MLDSAAdapter.observe out) 217) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7727142) [(2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216) [slice (SourceRefinement_MLDSAAdapter.observe out) 217] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3870317) [(2,2,7727142); (2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 217] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,3870317); (2,2,7727142); (2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 217] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 217] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 217] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 217] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,7727142); (2,1,7520273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 216; slice (SourceRefinement_MLDSAAdapter.observe out) 217] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_217 /states_217 /=.
qed.

(* CONTROL: LEAF_COORDINATE_217 *)
lemma leaf_217_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (217+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 217 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 217)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 217) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 217) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 217 SourceRefinement_MLDSAAdapter.leaf_index_217.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_217_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_217 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_217 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 217) 256 (SplitTree_MLDSAData.path 217)
    (states_217 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 217) 256
  (SplitTree_MLDSAData.path 217) (states_217 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_218 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218;
   slice (SourceRefinement_MLDSAAdapter.observe out) 218].

lemma path_shape_218 : SplitTree_MLDSAData.path 218 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,3430436)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_218 /=. qed.

lemma states_first_218 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_218 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_218 /first_state /slice /=. qed.

lemma states_last_218 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_218 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 218.
proof. by rewrite /states_218 /final_state /=. qed.

lemma leaf_218_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 218) (states_218 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 0 3870317
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_27_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 216 3870317 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 54 1 653275
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_54 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_54_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 216 218 653275 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 109 0 3430436
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_109 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_109_0.
have Efinal : edge_contract 8380417 2 1 218 218 3430436
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 218 218 3430436
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 218 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_218 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 218 218 3430436 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 218).
have T7 := trace_cons_intro 8380417 1 (2,1,3430436) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218) (slice (SourceRefinement_MLDSAAdapter.observe out) 218) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,653275) [(2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218) [slice (SourceRefinement_MLDSAAdapter.observe out) 218] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3870317) [(2,2,653275); (2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 218] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,3870317); (2,2,653275); (2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 218] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 218] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 218] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 218] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,3430436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 218] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_218 /states_218 /=.
qed.

(* CONTROL: LEAF_COORDINATE_218 *)
lemma leaf_218_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (218+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 218 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 218)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 218) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 218) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 218 SourceRefinement_MLDSAAdapter.leaf_index_218.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_218_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_218 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_218 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 218) 256 (SplitTree_MLDSAData.path 218)
    (states_218 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 218) 256
  (SplitTree_MLDSAData.path 218) (states_218 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_219 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218;
   slice (SourceRefinement_MLDSAAdapter.observe out) 219].

lemma path_shape_219 : SplitTree_MLDSAData.path 219 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,4949981)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_219 /=. qed.

lemma states_first_219 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_219 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_219 /first_state /slice /=. qed.

lemma states_last_219 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_219 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 219.
proof. by rewrite /states_219 /final_state /=. qed.

lemma leaf_219_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 219) (states_219 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 0 3870317
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_27_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 216 3870317 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 54 1 653275
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_54 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_54_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 216 218 653275 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 109 1 4949981
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_109 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_109_1.
have Efinal : edge_contract 8380417 2 1 218 219 4949981
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 218 219 4949981
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 219 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_219 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 218 219 4949981 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 219).
have T7 := trace_cons_intro 8380417 1 (2,1,4949981) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218) (slice (SourceRefinement_MLDSAAdapter.observe out) 219) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,653275) [(2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218) [slice (SourceRefinement_MLDSAAdapter.observe out) 219] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3870317) [(2,2,653275); (2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 219] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,3870317); (2,2,653275); (2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 219] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 219] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 219] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 219] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,3870317); (2,2,653275); (2,1,4949981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 218; slice (SourceRefinement_MLDSAAdapter.observe out) 219] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_219 /states_219 /=.
qed.

(* CONTROL: LEAF_COORDINATE_219 *)
lemma leaf_219_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (219+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 219 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 219)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 219) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 219) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 219 SourceRefinement_MLDSAAdapter.leaf_index_219.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_219_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_219 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_219 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 219) 256 (SplitTree_MLDSAData.path 219)
    (states_219 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 219) 256
  (SplitTree_MLDSAData.path 219) (states_219 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_220 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220;
   slice (SourceRefinement_MLDSAAdapter.observe out) 220].

lemma path_shape_220 : SplitTree_MLDSAData.path 220 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,140244)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_220 /=. qed.

lemma states_first_220 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_220 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_220 /first_state /slice /=. qed.

lemma states_last_220 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_220 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 220.
proof. by rewrite /states_220 /final_state /=. qed.

lemma leaf_220_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 220) (states_220 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 1 4510100
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_27_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 220 4510100 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 55 0 7921254
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_55 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_55_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 220 220 7921254 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 110 0 140244
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_110 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_110_0.
have Efinal : edge_contract 8380417 2 1 220 220 140244
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 220 220 140244
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 220 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_220 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 220 220 140244 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 220).
have T7 := trace_cons_intro 8380417 1 (2,1,140244) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220) (slice (SourceRefinement_MLDSAAdapter.observe out) 220) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7921254) [(2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220) [slice (SourceRefinement_MLDSAAdapter.observe out) 220] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4510100) [(2,2,7921254); (2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 220] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,4510100); (2,2,7921254); (2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 220] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 220] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 220] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 220] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,140244)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 220] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_220 /states_220 /=.
qed.

(* CONTROL: LEAF_COORDINATE_220 *)
lemma leaf_220_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (220+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 220 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 220)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 220) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 220) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 220 SourceRefinement_MLDSAAdapter.leaf_index_220.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_220_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_220 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_220 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 220) 256 (SplitTree_MLDSAData.path 220)
    (states_220 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 220) 256
  (SplitTree_MLDSAData.path 220) (states_220 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_221 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220;
   slice (SourceRefinement_MLDSAAdapter.observe out) 221].

lemma path_shape_221 : SplitTree_MLDSAData.path 221 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,8240173)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_221 /=. qed.

lemma states_first_221 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_221 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_221 /first_state /slice /=. qed.

lemma states_last_221 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_221 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 221.
proof. by rewrite /states_221 /final_state /=. qed.

lemma leaf_221_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 221) (states_221 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 1 4510100
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_27_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 220 4510100 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 55 0 7921254
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_55 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_55_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 220 220 7921254 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 110 1 8240173
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_110 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_110_1.
have Efinal : edge_contract 8380417 2 1 220 221 8240173
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 220 221 8240173
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 221 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_221 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 220 221 8240173 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 221).
have T7 := trace_cons_intro 8380417 1 (2,1,8240173) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220) (slice (SourceRefinement_MLDSAAdapter.observe out) 221) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7921254) [(2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220) [slice (SourceRefinement_MLDSAAdapter.observe out) 221] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4510100) [(2,2,7921254); (2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 221] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,4510100); (2,2,7921254); (2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 221] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 221] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 221] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 221] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,7921254); (2,1,8240173)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 220; slice (SourceRefinement_MLDSAAdapter.observe out) 221] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_221 /states_221 /=.
qed.

(* CONTROL: LEAF_COORDINATE_221 *)
lemma leaf_221_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (221+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 221 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 221)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 221) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 221) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 221 SourceRefinement_MLDSAAdapter.leaf_index_221.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_221_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_221 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_221 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 221) 256 (SplitTree_MLDSAData.path 221)
    (states_221 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 221) 256
  (SplitTree_MLDSAData.path 221) (states_221 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_222 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222;
   slice (SourceRefinement_MLDSAAdapter.observe out) 222].

lemma path_shape_222 : SplitTree_MLDSAData.path 222 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,6866265)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_222 /=. qed.

lemma states_first_222 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_222 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_222 /first_state /slice /=. qed.

lemma states_last_222 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_222 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 222.
proof. by rewrite /states_222 /final_state /=. qed.

lemma leaf_222_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 222) (states_222 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 1 4510100
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_27_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 220 4510100 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 55 1 459163
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_55 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_55_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 220 222 459163 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 111 0 6866265
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_111 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_111_0.
have Efinal : edge_contract 8380417 2 1 222 222 6866265
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 222 222 6866265
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 222 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_222 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 222 222 6866265 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 222).
have T7 := trace_cons_intro 8380417 1 (2,1,6866265) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222) (slice (SourceRefinement_MLDSAAdapter.observe out) 222) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,459163) [(2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222) [slice (SourceRefinement_MLDSAAdapter.observe out) 222] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4510100) [(2,2,459163); (2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 222] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,4510100); (2,2,459163); (2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 222] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 222] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 222] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 222] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,6866265)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 222] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_222 /states_222 /=.
qed.

(* CONTROL: LEAF_COORDINATE_222 *)
lemma leaf_222_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (222+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 222 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 222)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 222) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 222) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 222 SourceRefinement_MLDSAAdapter.leaf_index_222.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_222_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_222 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_222 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 222) 256 (SplitTree_MLDSAData.path 222)
    (states_222 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 222) 256
  (SplitTree_MLDSAData.path 222) (states_222 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_223 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222;
   slice (SourceRefinement_MLDSAAdapter.observe out) 223].

lemma path_shape_223 : SplitTree_MLDSAData.path 223 = [(2,128,3572223); (2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,1514152)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_223 /=. qed.

lemma states_first_223 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_223 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_223 /first_state /slice /=. qed.

lemma states_last_223 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_223 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 223.
proof. by rewrite /states_223 /final_state /=. qed.

lemma leaf_223_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 223) (states_223 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 3 0 5178987
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_3_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 192 192 5178987 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 6 1 7822959
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_6_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 192 208 7822959 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 13 1 3585098
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_13_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 208 216 3585098 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 27 1 4510100
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_27_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 216 220 4510100 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 55 1 459163
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_55 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_55_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 220 222 459163 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 111 1 1514152
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_111 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_111_1.
have Efinal : edge_contract 8380417 2 1 222 223 1514152
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 222 223 1514152
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 223 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_223 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 222 223 1514152 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 223).
have T7 := trace_cons_intro 8380417 1 (2,1,1514152) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222) (slice (SourceRefinement_MLDSAAdapter.observe out) 223) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,459163) [(2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222) [slice (SourceRefinement_MLDSAAdapter.observe out) 223] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4510100) [(2,2,459163); (2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 223] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3585098) [(2,4,4510100); (2,2,459163); (2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 223] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,7822959) [(2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 223] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5178987) [(2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 223] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4618904) [(2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 223] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,4618904); (2,32,5178987); (2,16,7822959); (2,8,3585098); (2,4,4510100); (2,2,459163); (2,1,1514152)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 192; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 208; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 216; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 220; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 222; slice (SourceRefinement_MLDSAAdapter.observe out) 223] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_223 /states_223 /=.
qed.

(* CONTROL: LEAF_COORDINATE_223 *)
lemma leaf_223_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (223+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 223 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 223)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 223) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 223) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 223 SourceRefinement_MLDSAAdapter.leaf_index_223.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_223_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_223 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_223 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 223) 256 (SplitTree_MLDSAData.path 223)
    (states_223 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 223) 256
  (SplitTree_MLDSAData.path 223) (states_223 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_192_224_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 192<=k<224 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=192) => E192.
+ rewrite E192 /=; exact (leaf_192_refinement ap out trace Hrelation).
case (k=193) => E193.
+ rewrite E193 /=; exact (leaf_193_refinement ap out trace Hrelation).
case (k=194) => E194.
+ rewrite E194 /=; exact (leaf_194_refinement ap out trace Hrelation).
case (k=195) => E195.
+ rewrite E195 /=; exact (leaf_195_refinement ap out trace Hrelation).
case (k=196) => E196.
+ rewrite E196 /=; exact (leaf_196_refinement ap out trace Hrelation).
case (k=197) => E197.
+ rewrite E197 /=; exact (leaf_197_refinement ap out trace Hrelation).
case (k=198) => E198.
+ rewrite E198 /=; exact (leaf_198_refinement ap out trace Hrelation).
case (k=199) => E199.
+ rewrite E199 /=; exact (leaf_199_refinement ap out trace Hrelation).
case (k=200) => E200.
+ rewrite E200 /=; exact (leaf_200_refinement ap out trace Hrelation).
case (k=201) => E201.
+ rewrite E201 /=; exact (leaf_201_refinement ap out trace Hrelation).
case (k=202) => E202.
+ rewrite E202 /=; exact (leaf_202_refinement ap out trace Hrelation).
case (k=203) => E203.
+ rewrite E203 /=; exact (leaf_203_refinement ap out trace Hrelation).
case (k=204) => E204.
+ rewrite E204 /=; exact (leaf_204_refinement ap out trace Hrelation).
case (k=205) => E205.
+ rewrite E205 /=; exact (leaf_205_refinement ap out trace Hrelation).
case (k=206) => E206.
+ rewrite E206 /=; exact (leaf_206_refinement ap out trace Hrelation).
case (k=207) => E207.
+ rewrite E207 /=; exact (leaf_207_refinement ap out trace Hrelation).
case (k=208) => E208.
+ rewrite E208 /=; exact (leaf_208_refinement ap out trace Hrelation).
case (k=209) => E209.
+ rewrite E209 /=; exact (leaf_209_refinement ap out trace Hrelation).
case (k=210) => E210.
+ rewrite E210 /=; exact (leaf_210_refinement ap out trace Hrelation).
case (k=211) => E211.
+ rewrite E211 /=; exact (leaf_211_refinement ap out trace Hrelation).
case (k=212) => E212.
+ rewrite E212 /=; exact (leaf_212_refinement ap out trace Hrelation).
case (k=213) => E213.
+ rewrite E213 /=; exact (leaf_213_refinement ap out trace Hrelation).
case (k=214) => E214.
+ rewrite E214 /=; exact (leaf_214_refinement ap out trace Hrelation).
case (k=215) => E215.
+ rewrite E215 /=; exact (leaf_215_refinement ap out trace Hrelation).
case (k=216) => E216.
+ rewrite E216 /=; exact (leaf_216_refinement ap out trace Hrelation).
case (k=217) => E217.
+ rewrite E217 /=; exact (leaf_217_refinement ap out trace Hrelation).
case (k=218) => E218.
+ rewrite E218 /=; exact (leaf_218_refinement ap out trace Hrelation).
case (k=219) => E219.
+ rewrite E219 /=; exact (leaf_219_refinement ap out trace Hrelation).
case (k=220) => E220.
+ rewrite E220 /=; exact (leaf_220_refinement ap out trace Hrelation).
case (k=221) => E221.
+ rewrite E221 /=; exact (leaf_221_refinement ap out trace Hrelation).
case (k=222) => E222.
+ rewrite E222 /=; exact (leaf_222_refinement ap out trace Hrelation).
have -> : k=223 by smt().
rewrite /=; exact (leaf_223_refinement ap out trace Hrelation).
qed.
