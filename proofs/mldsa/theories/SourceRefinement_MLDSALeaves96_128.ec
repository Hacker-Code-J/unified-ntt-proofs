require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_96 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe out) 96].

lemma path_shape_96 : SplitTree_MLDSAData.path 96 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,2998219)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_96 /=. qed.

lemma states_first_96 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_96 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_96 /first_state /slice /=. qed.

lemma states_last_96 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_96 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 96.
proof. by rewrite /states_96 /final_state /=. qed.

lemma leaf_96_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 96) (states_96 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 0 2071829
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_12_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 96 2071829 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 24 0 4213992
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_24_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 96 96 4213992 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 48 0 2998219
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_48 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_48_0.
have Efinal : edge_contract 8380417 2 1 96 96 2998219
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 96 96 2998219
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 96 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_96 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 96 96 2998219 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 96).
have T7 := trace_cons_intro 8380417 1 (2,1,2998219) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96) (slice (SourceRefinement_MLDSAAdapter.observe out) 96) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4213992) [(2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96) [slice (SourceRefinement_MLDSAAdapter.observe out) 96] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2071829) [(2,2,4213992); (2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 96] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,2071829); (2,2,4213992); (2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 96] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 96] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 96] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 96] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,2998219)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 96] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_96 /states_96 /=.
qed.

(* CONTROL: LEAF_COORDINATE_96 *)
lemma leaf_96_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (96+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 96 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 96)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 96) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 96) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 96 SourceRefinement_MLDSAAdapter.leaf_index_96.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_96_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_96 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_96 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 96) 256 (SplitTree_MLDSAData.path 96)
    (states_96 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 96) 256
  (SplitTree_MLDSAData.path 96) (states_96 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_97 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe out) 97].

lemma path_shape_97 : SplitTree_MLDSAData.path 97 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,5382198)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_97 /=. qed.

lemma states_first_97 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_97 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_97 /first_state /slice /=. qed.

lemma states_last_97 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_97 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 97.
proof. by rewrite /states_97 /final_state /=. qed.

lemma leaf_97_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 97) (states_97 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 0 2071829
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_12_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 96 2071829 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 24 0 4213992
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_24 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_24_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 96 96 4213992 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 48 1 5382198
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_48 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_48_1.
have Efinal : edge_contract 8380417 2 1 96 97 5382198
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 96 97 5382198
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 97 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_97 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 96 97 5382198 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 97).
have T7 := trace_cons_intro 8380417 1 (2,1,5382198) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96) (slice (SourceRefinement_MLDSAAdapter.observe out) 97) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4213992) [(2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96) [slice (SourceRefinement_MLDSAAdapter.observe out) 97] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2071829) [(2,2,4213992); (2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 97] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,2071829); (2,2,4213992); (2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 97] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 97] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 97] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 97] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4213992); (2,1,5382198)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 96; slice (SourceRefinement_MLDSAAdapter.observe out) 97] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_97 /states_97 /=.
qed.

(* CONTROL: LEAF_COORDINATE_97 *)
lemma leaf_97_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (97+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 97 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 97)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 97) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 97) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 97 SourceRefinement_MLDSAAdapter.leaf_index_97.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_97_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_97 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_97 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 97) 256 (SplitTree_MLDSAData.path 97)
    (states_97 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 97) 256
  (SplitTree_MLDSAData.path 97) (states_97 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_98 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98;
   slice (SourceRefinement_MLDSAAdapter.observe out) 98].

lemma path_shape_98 : SplitTree_MLDSAData.path 98 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,141835)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_98 /=. qed.

lemma states_first_98 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_98 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_98 /first_state /slice /=. qed.

lemma states_last_98 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_98 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 98.
proof. by rewrite /states_98 /final_state /=. qed.

lemma leaf_98_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 98) (states_98 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 0 2071829
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_12_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 96 2071829 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 24 1 4166425
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_24_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 96 98 4166425 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 49 0 141835
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_49 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_49_0.
have Efinal : edge_contract 8380417 2 1 98 98 141835
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 98 98 141835
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 98 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_98 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 98 98 141835 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 98).
have T7 := trace_cons_intro 8380417 1 (2,1,141835) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98) (slice (SourceRefinement_MLDSAAdapter.observe out) 98) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4166425) [(2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98) [slice (SourceRefinement_MLDSAAdapter.observe out) 98] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2071829) [(2,2,4166425); (2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 98] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,2071829); (2,2,4166425); (2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 98] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 98] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 98] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 98] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,141835)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 98] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_98 /states_98 /=.
qed.

(* CONTROL: LEAF_COORDINATE_98 *)
lemma leaf_98_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (98+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 98 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 98)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 98) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 98) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 98 SourceRefinement_MLDSAAdapter.leaf_index_98.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_98_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_98 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_98 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 98) 256 (SplitTree_MLDSAData.path 98)
    (states_98 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 98) 256
  (SplitTree_MLDSAData.path 98) (states_98 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_99 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98;
   slice (SourceRefinement_MLDSAAdapter.observe out) 99].

lemma path_shape_99 : SplitTree_MLDSAData.path 99 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,8238582)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_99 /=. qed.

lemma states_first_99 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_99 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_99 /first_state /slice /=. qed.

lemma states_last_99 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_99 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 99.
proof. by rewrite /states_99 /final_state /=. qed.

lemma leaf_99_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 99) (states_99 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 0 2071829
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_12_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 96 2071829 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 24 1 4166425
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_24 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_24_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 96 98 4166425 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 49 1 8238582
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_49 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_49_1.
have Efinal : edge_contract 8380417 2 1 98 99 8238582
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 98 99 8238582
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 99 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_99 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 98 99 8238582 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 99).
have T7 := trace_cons_intro 8380417 1 (2,1,8238582) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98) (slice (SourceRefinement_MLDSAAdapter.observe out) 99) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4166425) [(2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98) [slice (SourceRefinement_MLDSAAdapter.observe out) 99] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2071829) [(2,2,4166425); (2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 99] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,2071829); (2,2,4166425); (2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 99] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 99] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 99] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 99] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,2071829); (2,2,4166425); (2,1,8238582)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 98; slice (SourceRefinement_MLDSAAdapter.observe out) 99] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_99 /states_99 /=.
qed.

(* CONTROL: LEAF_COORDINATE_99 *)
lemma leaf_99_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (99+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 99 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 99)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 99) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 99) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 99 SourceRefinement_MLDSAAdapter.leaf_index_99.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_99_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_99 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_99 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 99) 256 (SplitTree_MLDSAData.path 99)
    (states_99 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 99) 256
  (SplitTree_MLDSAData.path 99) (states_99 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_100 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100;
   slice (SourceRefinement_MLDSAAdapter.observe out) 100].

lemma path_shape_100 : SplitTree_MLDSAData.path 100 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,8291116)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_100 /=. qed.

lemma states_first_100 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_100 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_100 /first_state /slice /=. qed.

lemma states_last_100 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_100 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 100.
proof. by rewrite /states_100 /final_state /=. qed.

lemma leaf_100_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 100) (states_100 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 1 6308588
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_12_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 100 6308588 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 25 0 4892034
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_25_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 100 100 4892034 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 50 0 8291116
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_50 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_50_0.
have Efinal : edge_contract 8380417 2 1 100 100 8291116
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 100 100 8291116
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 100 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_100 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 100 100 8291116 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 100).
have T7 := trace_cons_intro 8380417 1 (2,1,8291116) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100) (slice (SourceRefinement_MLDSAAdapter.observe out) 100) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4892034) [(2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100) [slice (SourceRefinement_MLDSAAdapter.observe out) 100] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6308588) [(2,2,4892034); (2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 100] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,6308588); (2,2,4892034); (2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 100] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 100] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 100] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 100] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,8291116)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 100] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_100 /states_100 /=.
qed.

(* CONTROL: LEAF_COORDINATE_100 *)
lemma leaf_100_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (100+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 100 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 100)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 100) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 100) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 100 SourceRefinement_MLDSAAdapter.leaf_index_100.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_100_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_100 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_100 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 100) 256 (SplitTree_MLDSAData.path 100)
    (states_100 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 100) 256
  (SplitTree_MLDSAData.path 100) (states_100 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_101 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100;
   slice (SourceRefinement_MLDSAAdapter.observe out) 101].

lemma path_shape_101 : SplitTree_MLDSAData.path 101 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,89301)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_101 /=. qed.

lemma states_first_101 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_101 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_101 /first_state /slice /=. qed.

lemma states_last_101 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_101 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 101.
proof. by rewrite /states_101 /final_state /=. qed.

lemma leaf_101_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 101) (states_101 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 1 6308588
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_12_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 100 6308588 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 25 0 4892034
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_25 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_25_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 100 100 4892034 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 50 1 89301
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_50 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_50_1.
have Efinal : edge_contract 8380417 2 1 100 101 89301
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 100 101 89301
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 101 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_101 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 100 101 89301 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 101).
have T7 := trace_cons_intro 8380417 1 (2,1,89301) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100) (slice (SourceRefinement_MLDSAAdapter.observe out) 101) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4892034) [(2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100) [slice (SourceRefinement_MLDSAAdapter.observe out) 101] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6308588) [(2,2,4892034); (2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 101] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,6308588); (2,2,4892034); (2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 101] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 101] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 101] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 101] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,4892034); (2,1,89301)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 100; slice (SourceRefinement_MLDSAAdapter.observe out) 101] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_101 /states_101 /=.
qed.

(* CONTROL: LEAF_COORDINATE_101 *)
lemma leaf_101_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (101+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 101 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 101)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 101) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 101) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 101 SourceRefinement_MLDSAAdapter.leaf_index_101.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_101_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_101 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_101 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 101) 256 (SplitTree_MLDSAData.path 101)
    (states_101 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 101) 256
  (SplitTree_MLDSAData.path 101) (states_101 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_102 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102;
   slice (SourceRefinement_MLDSAAdapter.observe out) 102].

lemma path_shape_102 : SplitTree_MLDSAData.path 102 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,2513018)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_102 /=. qed.

lemma states_first_102 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_102 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_102 /first_state /slice /=. qed.

lemma states_last_102 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_102 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 102.
proof. by rewrite /states_102 /final_state /=. qed.

lemma leaf_102_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 102) (states_102 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 1 6308588
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_12_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 100 6308588 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 25 1 3488383
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_25_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 100 102 3488383 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 51 0 2513018
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_51 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_51_0.
have Efinal : edge_contract 8380417 2 1 102 102 2513018
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 102 102 2513018
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 102 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_102 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 102 102 2513018 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 102).
have T7 := trace_cons_intro 8380417 1 (2,1,2513018) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102) (slice (SourceRefinement_MLDSAAdapter.observe out) 102) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3488383) [(2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102) [slice (SourceRefinement_MLDSAAdapter.observe out) 102] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6308588) [(2,2,3488383); (2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 102] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,6308588); (2,2,3488383); (2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 102] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 102] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 102] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 102] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,2513018)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 102] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_102 /states_102 /=.
qed.

(* CONTROL: LEAF_COORDINATE_102 *)
lemma leaf_102_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (102+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 102 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 102)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 102) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 102) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 102 SourceRefinement_MLDSAAdapter.leaf_index_102.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_102_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_102 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_102 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 102) 256 (SplitTree_MLDSAData.path 102)
    (states_102 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 102) 256
  (SplitTree_MLDSAData.path 102) (states_102 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_103 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102;
   slice (SourceRefinement_MLDSAAdapter.observe out) 103].

lemma path_shape_103 : SplitTree_MLDSAData.path 103 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,5867399)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_103 /=. qed.

lemma states_first_103 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_103 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_103 /first_state /slice /=. qed.

lemma states_last_103 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_103 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 103.
proof. by rewrite /states_103 /final_state /=. qed.

lemma leaf_103_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 103) (states_103 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 0 676590
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_6_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 96 676590 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 12 1 6308588
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_12 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_12_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 96 100 6308588 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 25 1 3488383
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_25 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_25_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 100 102 3488383 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 51 1 5867399
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_51 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_51_1.
have Efinal : edge_contract 8380417 2 1 102 103 5867399
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 102 103 5867399
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 103 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_103 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 102 103 5867399 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 103).
have T7 := trace_cons_intro 8380417 1 (2,1,5867399) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102) (slice (SourceRefinement_MLDSAAdapter.observe out) 103) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3488383) [(2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102) [slice (SourceRefinement_MLDSAAdapter.observe out) 103] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6308588) [(2,2,3488383); (2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 103] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,676590) [(2,4,6308588); (2,2,3488383); (2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 103] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 103] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 103] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 103] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,676590); (2,4,6308588); (2,2,3488383); (2,1,5867399)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 100; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 102; slice (SourceRefinement_MLDSAAdapter.observe out) 103] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_103 /states_103 /=.
qed.

(* CONTROL: LEAF_COORDINATE_103 *)
lemma leaf_103_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (103+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 103 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 103)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 103) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 103) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 103 SourceRefinement_MLDSAAdapter.leaf_index_103.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_103_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_103 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_103 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 103) 256 (SplitTree_MLDSAData.path 103)
    (states_103 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 103) 256
  (SplitTree_MLDSAData.path 103) (states_103 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_104 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe out) 104].

lemma path_shape_104 : SplitTree_MLDSAData.path 104 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,7025525)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_104 /=. qed.

lemma states_first_104 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_104 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_104 /first_state /slice /=. qed.

lemma states_last_104 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_104 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 104.
proof. by rewrite /states_104 /final_state /=. qed.

lemma leaf_104_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 104) (states_104 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 0 4361428
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_13_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 104 4361428 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 26 0 1987814
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_26_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 104 104 1987814 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 52 0 7025525
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_52 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_52_0.
have Efinal : edge_contract 8380417 2 1 104 104 7025525
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 104 104 7025525
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 104 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_104 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 104 104 7025525 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 104).
have T7 := trace_cons_intro 8380417 1 (2,1,7025525) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104) (slice (SourceRefinement_MLDSAAdapter.observe out) 104) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1987814) [(2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104) [slice (SourceRefinement_MLDSAAdapter.observe out) 104] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4361428) [(2,2,1987814); (2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 104] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4361428); (2,2,1987814); (2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 104] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 104] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 104] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 104] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,7025525)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 104] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_104 /states_104 /=.
qed.

(* CONTROL: LEAF_COORDINATE_104 *)
lemma leaf_104_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (104+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 104 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 104)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 104) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 104) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 104 SourceRefinement_MLDSAAdapter.leaf_index_104.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_104_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_104 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_104 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 104) 256 (SplitTree_MLDSAData.path 104)
    (states_104 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 104) 256
  (SplitTree_MLDSAData.path 104) (states_104 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_105 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe out) 105].

lemma path_shape_105 : SplitTree_MLDSAData.path 105 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,1354892)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_105 /=. qed.

lemma states_first_105 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_105 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_105 /first_state /slice /=. qed.

lemma states_last_105 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_105 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 105.
proof. by rewrite /states_105 /final_state /=. qed.

lemma leaf_105_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 105) (states_105 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 0 4361428
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_13_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 104 4361428 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 26 0 1987814
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_26 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_26_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 104 104 1987814 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 52 1 1354892
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_52 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_52_1.
have Efinal : edge_contract 8380417 2 1 104 105 1354892
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 104 105 1354892
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 105 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_105 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 104 105 1354892 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 105).
have T7 := trace_cons_intro 8380417 1 (2,1,1354892) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104) (slice (SourceRefinement_MLDSAAdapter.observe out) 105) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1987814) [(2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104) [slice (SourceRefinement_MLDSAAdapter.observe out) 105] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4361428) [(2,2,1987814); (2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 105] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4361428); (2,2,1987814); (2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 105] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 105] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 105] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 105] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,1987814); (2,1,1354892)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 104; slice (SourceRefinement_MLDSAAdapter.observe out) 105] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_105 /states_105 /=.
qed.

(* CONTROL: LEAF_COORDINATE_105 *)
lemma leaf_105_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (105+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 105 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 105)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 105) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 105) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 105 SourceRefinement_MLDSAAdapter.leaf_index_105.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_105_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_105 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_105 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 105) 256 (SplitTree_MLDSAData.path 105)
    (states_105 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 105) 256
  (SplitTree_MLDSAData.path 105) (states_105 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_106 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106;
   slice (SourceRefinement_MLDSAAdapter.observe out) 106].

lemma path_shape_106 : SplitTree_MLDSAData.path 106 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,613238)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_106 /=. qed.

lemma states_first_106 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_106 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_106 /first_state /slice /=. qed.

lemma states_last_106 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_106 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 106.
proof. by rewrite /states_106 /final_state /=. qed.

lemma leaf_106_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 106) (states_106 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 0 4361428
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_13_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 104 4361428 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 26 1 6392603
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_26_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 104 106 6392603 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 53 0 613238
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_53 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_53_0.
have Efinal : edge_contract 8380417 2 1 106 106 613238
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 106 106 613238
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 106 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_106 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 106 106 613238 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 106).
have T7 := trace_cons_intro 8380417 1 (2,1,613238) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106) (slice (SourceRefinement_MLDSAAdapter.observe out) 106) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6392603) [(2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106) [slice (SourceRefinement_MLDSAAdapter.observe out) 106] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4361428) [(2,2,6392603); (2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 106] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4361428); (2,2,6392603); (2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 106] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 106] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 106] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 106] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,613238)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 106] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_106 /states_106 /=.
qed.

(* CONTROL: LEAF_COORDINATE_106 *)
lemma leaf_106_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (106+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 106 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 106)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 106) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 106) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 106 SourceRefinement_MLDSAAdapter.leaf_index_106.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_106_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_106 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_106 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 106) 256 (SplitTree_MLDSAData.path 106)
    (states_106 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 106) 256
  (SplitTree_MLDSAData.path 106) (states_106 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_107 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106;
   slice (SourceRefinement_MLDSAAdapter.observe out) 107].

lemma path_shape_107 : SplitTree_MLDSAData.path 107 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,7767179)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_107 /=. qed.

lemma states_first_107 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_107 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_107 /first_state /slice /=. qed.

lemma states_last_107 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_107 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 107.
proof. by rewrite /states_107 /final_state /=. qed.

lemma leaf_107_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 107) (states_107 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 0 4361428
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_13_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 104 4361428 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 26 1 6392603
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_26 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_26_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 104 106 6392603 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 53 1 7767179
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_53 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_53_1.
have Efinal : edge_contract 8380417 2 1 106 107 7767179
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 106 107 7767179
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 107 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_107 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 106 107 7767179 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 107).
have T7 := trace_cons_intro 8380417 1 (2,1,7767179) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106) (slice (SourceRefinement_MLDSAAdapter.observe out) 107) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6392603) [(2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106) [slice (SourceRefinement_MLDSAAdapter.observe out) 107] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4361428) [(2,2,6392603); (2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 107] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4361428); (2,2,6392603); (2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 107] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 107] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 107] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 107] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4361428); (2,2,6392603); (2,1,7767179)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 106; slice (SourceRefinement_MLDSAAdapter.observe out) 107] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_107 /states_107 /=.
qed.

(* CONTROL: LEAF_COORDINATE_107 *)
lemma leaf_107_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (107+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 107 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 107)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 107) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 107) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 107 SourceRefinement_MLDSAAdapter.leaf_index_107.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_107_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_107 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_107 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 107) 256 (SplitTree_MLDSAData.path 107)
    (states_107 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 107) 256
  (SplitTree_MLDSAData.path 107) (states_107 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_108 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108;
   slice (SourceRefinement_MLDSAAdapter.observe out) 108].

lemma path_shape_108 : SplitTree_MLDSAData.path 108 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,7070156)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_108 /=. qed.

lemma states_first_108 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_108 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_108 /first_state /slice /=. qed.

lemma states_last_108 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_108 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 108.
proof. by rewrite /states_108 /final_state /=. qed.

lemma leaf_108_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 108) (states_108 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 1 4018989
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_13_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 108 4018989 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 27 0 5183169
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_27_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 108 108 5183169 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 54 0 7070156
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_54 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_54_0.
have Efinal : edge_contract 8380417 2 1 108 108 7070156
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 108 108 7070156
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 108 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_108 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 108 108 7070156 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 108).
have T7 := trace_cons_intro 8380417 1 (2,1,7070156) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108) (slice (SourceRefinement_MLDSAAdapter.observe out) 108) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5183169) [(2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108) [slice (SourceRefinement_MLDSAAdapter.observe out) 108] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4018989) [(2,2,5183169); (2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 108] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4018989); (2,2,5183169); (2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 108] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 108] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 108] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 108] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,7070156)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 108] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_108 /states_108 /=.
qed.

(* CONTROL: LEAF_COORDINATE_108 *)
lemma leaf_108_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (108+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 108 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 108)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 108) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 108) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 108 SourceRefinement_MLDSAAdapter.leaf_index_108.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_108_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_108 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_108 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 108) 256 (SplitTree_MLDSAData.path 108)
    (states_108 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 108) 256
  (SplitTree_MLDSAData.path 108) (states_108 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_109 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108;
   slice (SourceRefinement_MLDSAAdapter.observe out) 109].

lemma path_shape_109 : SplitTree_MLDSAData.path 109 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,1310261)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_109 /=. qed.

lemma states_first_109 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_109 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_109 /first_state /slice /=. qed.

lemma states_last_109 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_109 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 109.
proof. by rewrite /states_109 /final_state /=. qed.

lemma leaf_109_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 109) (states_109 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 1 4018989
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_13_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 108 4018989 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 27 0 5183169
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_27 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_27_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 108 108 5183169 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 54 1 1310261
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_54 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_54_1.
have Efinal : edge_contract 8380417 2 1 108 109 1310261
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 108 109 1310261
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 109 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_109 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 108 109 1310261 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 109).
have T7 := trace_cons_intro 8380417 1 (2,1,1310261) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108) (slice (SourceRefinement_MLDSAAdapter.observe out) 109) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5183169) [(2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108) [slice (SourceRefinement_MLDSAAdapter.observe out) 109] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4018989) [(2,2,5183169); (2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 109] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4018989); (2,2,5183169); (2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 109] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 109] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 109] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 109] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,5183169); (2,1,1310261)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 108; slice (SourceRefinement_MLDSAAdapter.observe out) 109] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_109 /states_109 /=.
qed.

(* CONTROL: LEAF_COORDINATE_109 *)
lemma leaf_109_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (109+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 109 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 109)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 109) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 109) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 109 SourceRefinement_MLDSAAdapter.leaf_index_109.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_109_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_109 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_109 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 109) 256 (SplitTree_MLDSAData.path 109)
    (states_109 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 109) 256
  (SplitTree_MLDSAData.path 109) (states_109 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_110 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110;
   slice (SourceRefinement_MLDSAAdapter.observe out) 110].

lemma path_shape_110 : SplitTree_MLDSAData.path 110 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,6161950)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_110 /=. qed.

lemma states_first_110 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_110 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_110 /first_state /slice /=. qed.

lemma states_last_110 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_110 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 110.
proof. by rewrite /states_110 /final_state /=. qed.

lemma leaf_110_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 110) (states_110 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 1 4018989
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_13_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 108 4018989 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 27 1 3197248
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_27_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 108 110 3197248 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 55 0 6161950
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_55 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_55_0.
have Efinal : edge_contract 8380417 2 1 110 110 6161950
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 110 110 6161950
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 110 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_110 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 110 110 6161950 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 110).
have T7 := trace_cons_intro 8380417 1 (2,1,6161950) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110) (slice (SourceRefinement_MLDSAAdapter.observe out) 110) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3197248) [(2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110) [slice (SourceRefinement_MLDSAAdapter.observe out) 110] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4018989) [(2,2,3197248); (2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 110] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4018989); (2,2,3197248); (2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 110] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 110] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 110] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 110] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,6161950)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 110] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_110 /states_110 /=.
qed.

(* CONTROL: LEAF_COORDINATE_110 *)
lemma leaf_110_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (110+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 110 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 110)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 110) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 110) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 110 SourceRefinement_MLDSAAdapter.leaf_index_110.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_110_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_110 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_110 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 110) 256 (SplitTree_MLDSAData.path 110)
    (states_110 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 110) 256
  (SplitTree_MLDSAData.path 110) (states_110 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_111 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110;
   slice (SourceRefinement_MLDSAAdapter.observe out) 111].

lemma path_shape_111 : SplitTree_MLDSAData.path 111 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,2218467)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_111 /=. qed.

lemma states_first_111 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_111 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_111 /first_state /slice /=. qed.

lemma states_last_111 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_111 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 111.
proof. by rewrite /states_111 /final_state /=. qed.

lemma leaf_111_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 111) (states_111 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 0 2129892
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_3_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 96 2129892 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 6 1 7703827
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_6 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_6_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 96 104 7703827 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 13 1 4018989
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_13 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_13_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 104 108 4018989 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 27 1 3197248
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_27 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_27_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 108 110 3197248 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 55 1 2218467
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_55 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_55_1.
have Efinal : edge_contract 8380417 2 1 110 111 2218467
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 110 111 2218467
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 111 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_111 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 110 111 2218467 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 111).
have T7 := trace_cons_intro 8380417 1 (2,1,2218467) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110) (slice (SourceRefinement_MLDSAAdapter.observe out) 111) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3197248) [(2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110) [slice (SourceRefinement_MLDSAAdapter.observe out) 111] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4018989) [(2,2,3197248); (2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 111] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7703827) [(2,4,4018989); (2,2,3197248); (2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 111] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2129892) [(2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 111] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 111] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 111] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,2129892); (2,8,7703827); (2,4,4018989); (2,2,3197248); (2,1,2218467)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 104; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 108; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 110; slice (SourceRefinement_MLDSAAdapter.observe out) 111] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_111 /states_111 /=.
qed.

(* CONTROL: LEAF_COORDINATE_111 *)
lemma leaf_111_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (111+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 111 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 111)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 111) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 111) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 111 SourceRefinement_MLDSAAdapter.leaf_index_111.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_111_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_111 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_111 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 111) 256 (SplitTree_MLDSAData.path 111)
    (states_111 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 111) 256
  (SplitTree_MLDSAData.path 111) (states_111 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_112 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe out) 112].

lemma path_shape_112 : SplitTree_MLDSAData.path 112 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,7921677)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_112 /=. qed.

lemma states_first_112 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_112 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_112 /first_state /slice /=. qed.

lemma states_last_112 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_112 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 112.
proof. by rewrite /states_112 /final_state /=. qed.

lemma leaf_112_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 112) (states_112 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 0 3241972
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_14_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 112 3241972 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 28 0 1736313
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_28_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 112 112 1736313 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 56 0 7921677
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_56 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_56_0.
have Efinal : edge_contract 8380417 2 1 112 112 7921677
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 112 112 7921677
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 112 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_112 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 112 112 7921677 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 112).
have T7 := trace_cons_intro 8380417 1 (2,1,7921677) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112) (slice (SourceRefinement_MLDSAAdapter.observe out) 112) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1736313) [(2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112) [slice (SourceRefinement_MLDSAAdapter.observe out) 112] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3241972) [(2,2,1736313); (2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 112] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,3241972); (2,2,1736313); (2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 112] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 112] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 112] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 112] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,7921677)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 112] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_112 /states_112 /=.
qed.

(* CONTROL: LEAF_COORDINATE_112 *)
lemma leaf_112_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (112+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 112 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 112)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 112) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 112) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 112 SourceRefinement_MLDSAAdapter.leaf_index_112.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_112_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_112 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_112 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 112) 256 (SplitTree_MLDSAData.path 112)
    (states_112 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 112) 256
  (SplitTree_MLDSAData.path 112) (states_112 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_113 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe out) 113].

lemma path_shape_113 : SplitTree_MLDSAData.path 113 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,458740)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_113 /=. qed.

lemma states_first_113 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_113 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_113 /first_state /slice /=. qed.

lemma states_last_113 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_113 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 113.
proof. by rewrite /states_113 /final_state /=. qed.

lemma leaf_113_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 113) (states_113 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 0 3241972
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_14_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 112 3241972 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 28 0 1736313
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_28 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_28_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 112 112 1736313 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 56 1 458740
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_56 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_56_1.
have Efinal : edge_contract 8380417 2 1 112 113 458740
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 112 113 458740
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 113 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_113 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 112 113 458740 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 113).
have T7 := trace_cons_intro 8380417 1 (2,1,458740) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112) (slice (SourceRefinement_MLDSAAdapter.observe out) 113) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1736313) [(2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112) [slice (SourceRefinement_MLDSAAdapter.observe out) 113] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3241972) [(2,2,1736313); (2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 113] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,3241972); (2,2,1736313); (2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 113] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 113] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 113] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 113] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,1736313); (2,1,458740)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 112; slice (SourceRefinement_MLDSAAdapter.observe out) 113] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_113 /states_113 /=.
qed.

(* CONTROL: LEAF_COORDINATE_113 *)
lemma leaf_113_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (113+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 113 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 113)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 113) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 113) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 113 SourceRefinement_MLDSAAdapter.leaf_index_113.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_113_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_113 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_113 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 113) 256 (SplitTree_MLDSAData.path 113)
    (states_113 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 113) 256
  (SplitTree_MLDSAData.path 113) (states_113 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_114 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114;
   slice (SourceRefinement_MLDSAAdapter.observe out) 114].

lemma path_shape_114 : SplitTree_MLDSAData.path 114 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,6458423)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_114 /=. qed.

lemma states_first_114 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_114 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_114 /first_state /slice /=. qed.

lemma states_last_114 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_114 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 114.
proof. by rewrite /states_114 /final_state /=. qed.

lemma leaf_114_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 114) (states_114 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 0 3241972
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_14_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 112 3241972 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 28 1 6644104
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_28_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 112 114 6644104 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 57 0 6458423
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_57 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_57_0.
have Efinal : edge_contract 8380417 2 1 114 114 6458423
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 114 114 6458423
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 114 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_114 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 114 114 6458423 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 114).
have T7 := trace_cons_intro 8380417 1 (2,1,6458423) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114) (slice (SourceRefinement_MLDSAAdapter.observe out) 114) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6644104) [(2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114) [slice (SourceRefinement_MLDSAAdapter.observe out) 114] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3241972) [(2,2,6644104); (2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 114] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,3241972); (2,2,6644104); (2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 114] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 114] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 114] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 114] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,6458423)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 114] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_114 /states_114 /=.
qed.

(* CONTROL: LEAF_COORDINATE_114 *)
lemma leaf_114_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (114+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 114 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 114)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 114) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 114) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 114 SourceRefinement_MLDSAAdapter.leaf_index_114.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_114_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_114 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_114 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 114) 256 (SplitTree_MLDSAData.path 114)
    (states_114 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 114) 256
  (SplitTree_MLDSAData.path 114) (states_114 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_115 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114;
   slice (SourceRefinement_MLDSAAdapter.observe out) 115].

lemma path_shape_115 : SplitTree_MLDSAData.path 115 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,1921994)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_115 /=. qed.

lemma states_first_115 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_115 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_115 /first_state /slice /=. qed.

lemma states_last_115 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_115 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 115.
proof. by rewrite /states_115 /final_state /=. qed.

lemma leaf_115_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 115) (states_115 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 0 3241972
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_14_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 112 3241972 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 28 1 6644104
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_28 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_28_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 112 114 6644104 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 57 1 1921994
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_57 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_57_1.
have Efinal : edge_contract 8380417 2 1 114 115 1921994
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 114 115 1921994
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 115 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_115 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 114 115 1921994 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 115).
have T7 := trace_cons_intro 8380417 1 (2,1,1921994) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114) (slice (SourceRefinement_MLDSAAdapter.observe out) 115) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6644104) [(2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114) [slice (SourceRefinement_MLDSAAdapter.observe out) 115] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3241972) [(2,2,6644104); (2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 115] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,3241972); (2,2,6644104); (2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 115] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 115] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 115] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 115] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,3241972); (2,2,6644104); (2,1,1921994)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 114; slice (SourceRefinement_MLDSAAdapter.observe out) 115] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_115 /states_115 /=.
qed.

(* CONTROL: LEAF_COORDINATE_115 *)
lemma leaf_115_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (115+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 115 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 115)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 115) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 115) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 115 SourceRefinement_MLDSAAdapter.leaf_index_115.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_115_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_115 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_115 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 115) 256 (SplitTree_MLDSAData.path 115)
    (states_115 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 115) 256
  (SplitTree_MLDSAData.path 115) (states_115 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_116 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116;
   slice (SourceRefinement_MLDSAAdapter.observe out) 116].

lemma path_shape_116 : SplitTree_MLDSAData.path 116 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4040196)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_116 /=. qed.

lemma states_first_116 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_116 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_116 /first_state /slice /=. qed.

lemma states_last_116 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_116 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 116.
proof. by rewrite /states_116 /final_state /=. qed.

lemma leaf_116_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 116) (states_116 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 1 5138445
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_14_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 116 5138445 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 29 0 235407
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_29_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 116 116 235407 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 58 0 4040196
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_58 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_58_0.
have Efinal : edge_contract 8380417 2 1 116 116 4040196
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 116 116 4040196
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 116 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_116 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 116 116 4040196 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 116).
have T7 := trace_cons_intro 8380417 1 (2,1,4040196) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116) (slice (SourceRefinement_MLDSAAdapter.observe out) 116) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,235407) [(2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116) [slice (SourceRefinement_MLDSAAdapter.observe out) 116] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5138445) [(2,2,235407); (2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 116] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,5138445); (2,2,235407); (2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 116] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 116] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 116] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 116] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4040196)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 116] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_116 /states_116 /=.
qed.

(* CONTROL: LEAF_COORDINATE_116 *)
lemma leaf_116_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (116+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 116 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 116)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 116) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 116) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 116 SourceRefinement_MLDSAAdapter.leaf_index_116.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_116_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_116 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_116 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 116) 256 (SplitTree_MLDSAData.path 116)
    (states_116 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 116) 256
  (SplitTree_MLDSAData.path 116) (states_116 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_117 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116;
   slice (SourceRefinement_MLDSAAdapter.observe out) 117].

lemma path_shape_117 : SplitTree_MLDSAData.path 117 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4340221)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_117 /=. qed.

lemma states_first_117 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_117 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_117 /first_state /slice /=. qed.

lemma states_last_117 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_117 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 117.
proof. by rewrite /states_117 /final_state /=. qed.

lemma leaf_117_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 117) (states_117 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 1 5138445
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_14_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 116 5138445 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 29 0 235407
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_29 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_29_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 116 116 235407 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 58 1 4340221
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_58 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_58_1.
have Efinal : edge_contract 8380417 2 1 116 117 4340221
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 116 117 4340221
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 117 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_117 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 116 117 4340221 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 117).
have T7 := trace_cons_intro 8380417 1 (2,1,4340221) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116) (slice (SourceRefinement_MLDSAAdapter.observe out) 117) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,235407) [(2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116) [slice (SourceRefinement_MLDSAAdapter.observe out) 117] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5138445) [(2,2,235407); (2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 117] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,5138445); (2,2,235407); (2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 117] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 117] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 117] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 117] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,235407); (2,1,4340221)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 116; slice (SourceRefinement_MLDSAAdapter.observe out) 117] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_117 /states_117 /=.
qed.

(* CONTROL: LEAF_COORDINATE_117 *)
lemma leaf_117_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (117+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 117 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 117)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 117) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 117) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 117 SourceRefinement_MLDSAAdapter.leaf_index_117.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_117_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_117 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_117 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 117) 256 (SplitTree_MLDSAData.path 117)
    (states_117 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 117) 256
  (SplitTree_MLDSAData.path 117) (states_117 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_118 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118;
   slice (SourceRefinement_MLDSAAdapter.observe out) 118].

lemma path_shape_118 : SplitTree_MLDSAData.path 118 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,4908348)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_118 /=. qed.

lemma states_first_118 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_118 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_118 /first_state /slice /=. qed.

lemma states_last_118 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_118 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 118.
proof. by rewrite /states_118 /final_state /=. qed.

lemma leaf_118_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 118) (states_118 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 1 5138445
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_14_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 116 5138445 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 29 1 8145010
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_29_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 116 118 8145010 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 59 0 4908348
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_59 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_59_0.
have Efinal : edge_contract 8380417 2 1 118 118 4908348
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 118 118 4908348
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 118 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_118 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 118 118 4908348 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 118).
have T7 := trace_cons_intro 8380417 1 (2,1,4908348) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118) (slice (SourceRefinement_MLDSAAdapter.observe out) 118) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8145010) [(2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118) [slice (SourceRefinement_MLDSAAdapter.observe out) 118] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5138445) [(2,2,8145010); (2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 118] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,5138445); (2,2,8145010); (2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 118] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 118] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 118] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 118] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,4908348)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 118] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_118 /states_118 /=.
qed.

(* CONTROL: LEAF_COORDINATE_118 *)
lemma leaf_118_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (118+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 118 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 118)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 118) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 118) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 118 SourceRefinement_MLDSAAdapter.leaf_index_118.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_118_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_118 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_118 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 118) 256 (SplitTree_MLDSAData.path 118)
    (states_118 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 118) 256
  (SplitTree_MLDSAData.path 118) (states_118 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_119 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118;
   slice (SourceRefinement_MLDSAAdapter.observe out) 119].

lemma path_shape_119 : SplitTree_MLDSAData.path 119 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,3472069)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_119 /=. qed.

lemma states_first_119 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_119 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_119 /first_state /slice /=. qed.

lemma states_last_119 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_119 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 119.
proof. by rewrite /states_119 /final_state /=. qed.

lemma leaf_119_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 119) (states_119 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 0 7044481
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_7_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 112 7044481 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 14 1 5138445
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_14 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_14_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 112 116 5138445 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 29 1 8145010
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_29 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_29_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 116 118 8145010 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 59 1 3472069
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_59 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_59_1.
have Efinal : edge_contract 8380417 2 1 118 119 3472069
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 118 119 3472069
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 119 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_119 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 118 119 3472069 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 119).
have T7 := trace_cons_intro 8380417 1 (2,1,3472069) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118) (slice (SourceRefinement_MLDSAAdapter.observe out) 119) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8145010) [(2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118) [slice (SourceRefinement_MLDSAAdapter.observe out) 119] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,5138445) [(2,2,8145010); (2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 119] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7044481) [(2,4,5138445); (2,2,8145010); (2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 119] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 119] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 119] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 119] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,7044481); (2,4,5138445); (2,2,8145010); (2,1,3472069)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 116; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 118; slice (SourceRefinement_MLDSAAdapter.observe out) 119] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_119 /states_119 /=.
qed.

(* CONTROL: LEAF_COORDINATE_119 *)
lemma leaf_119_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (119+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 119 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 119)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 119) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 119) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 119 SourceRefinement_MLDSAAdapter.leaf_index_119.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_119_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_119 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_119 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 119) 256 (SplitTree_MLDSAData.path 119)
    (states_119 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 119) 256
  (SplitTree_MLDSAData.path 119) (states_119 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_120 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe out) 120].

lemma path_shape_120 : SplitTree_MLDSAData.path 120 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,2039144)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_120 /=. qed.

lemma states_first_120 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_120 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_120 /first_state /slice /=. qed.

lemma states_last_120 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_120 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 120.
proof. by rewrite /states_120 /final_state /=. qed.

lemma leaf_120_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 120) (states_120 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 0 2156050
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_15_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 120 2156050 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 30 0 5130263
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_30_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 120 120 5130263 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 60 0 2039144
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_60 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_60_0.
have Efinal : edge_contract 8380417 2 1 120 120 2039144
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 120 120 2039144
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 120 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_120 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 120 120 2039144 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 120).
have T7 := trace_cons_intro 8380417 1 (2,1,2039144) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120) (slice (SourceRefinement_MLDSAAdapter.observe out) 120) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5130263) [(2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120) [slice (SourceRefinement_MLDSAAdapter.observe out) 120] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2156050) [(2,2,5130263); (2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 120] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,2156050); (2,2,5130263); (2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 120] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 120] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 120] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 120] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,2039144)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 120] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_120 /states_120 /=.
qed.

(* CONTROL: LEAF_COORDINATE_120 *)
lemma leaf_120_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (120+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 120 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 120)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 120) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 120) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 120 SourceRefinement_MLDSAAdapter.leaf_index_120.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_120_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_120 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_120 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 120) 256 (SplitTree_MLDSAData.path 120)
    (states_120 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 120) 256
  (SplitTree_MLDSAData.path 120) (states_120 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_121 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe out) 121].

lemma path_shape_121 : SplitTree_MLDSAData.path 121 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,6341273)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_121 /=. qed.

lemma states_first_121 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_121 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_121 /first_state /slice /=. qed.

lemma states_last_121 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_121 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 121.
proof. by rewrite /states_121 /final_state /=. qed.

lemma leaf_121_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 121) (states_121 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 0 2156050
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_15_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 120 2156050 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 30 0 5130263
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_30 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_30_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 120 120 5130263 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 60 1 6341273
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_60 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_60_1.
have Efinal : edge_contract 8380417 2 1 120 121 6341273
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 120 121 6341273
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 121 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_121 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 120 121 6341273 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 121).
have T7 := trace_cons_intro 8380417 1 (2,1,6341273) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120) (slice (SourceRefinement_MLDSAAdapter.observe out) 121) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5130263) [(2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120) [slice (SourceRefinement_MLDSAAdapter.observe out) 121] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2156050) [(2,2,5130263); (2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 121] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,2156050); (2,2,5130263); (2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 121] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 121] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 121] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 121] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,5130263); (2,1,6341273)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 120; slice (SourceRefinement_MLDSAAdapter.observe out) 121] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_121 /states_121 /=.
qed.

(* CONTROL: LEAF_COORDINATE_121 *)
lemma leaf_121_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (121+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 121 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 121)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 121) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 121) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 121 SourceRefinement_MLDSAAdapter.leaf_index_121.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_121_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_121 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_121 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 121) 256 (SplitTree_MLDSAData.path 121)
    (states_121 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 121) 256
  (SplitTree_MLDSAData.path 121) (states_121 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_122 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122;
   slice (SourceRefinement_MLDSAAdapter.observe out) 122].

lemma path_shape_122 : SplitTree_MLDSAData.path 122 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,6500539)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_122 /=. qed.

lemma states_first_122 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_122 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_122 /first_state /slice /=. qed.

lemma states_last_122 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_122 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 122.
proof. by rewrite /states_122 /final_state /=. qed.

lemma leaf_122_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 122) (states_122 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 0 2156050
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_15_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 120 2156050 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 30 1 3250154
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_30_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 120 122 3250154 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 61 0 6500539
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_61 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_61_0.
have Efinal : edge_contract 8380417 2 1 122 122 6500539
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 122 122 6500539
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 122 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_122 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 122 122 6500539 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 122).
have T7 := trace_cons_intro 8380417 1 (2,1,6500539) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122) (slice (SourceRefinement_MLDSAAdapter.observe out) 122) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3250154) [(2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122) [slice (SourceRefinement_MLDSAAdapter.observe out) 122] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2156050) [(2,2,3250154); (2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 122] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,2156050); (2,2,3250154); (2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 122] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 122] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 122] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 122] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,6500539)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 122] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_122 /states_122 /=.
qed.

(* CONTROL: LEAF_COORDINATE_122 *)
lemma leaf_122_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (122+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 122 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 122)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 122) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 122) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 122 SourceRefinement_MLDSAAdapter.leaf_index_122.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_122_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_122 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_122 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 122) 256 (SplitTree_MLDSAData.path 122)
    (states_122 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 122) 256
  (SplitTree_MLDSAData.path 122) (states_122 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_123 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122;
   slice (SourceRefinement_MLDSAAdapter.observe out) 123].

lemma path_shape_123 : SplitTree_MLDSAData.path 123 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,1879878)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_123 /=. qed.

lemma states_first_123 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_123 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_123 /first_state /slice /=. qed.

lemma states_last_123 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_123 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 123.
proof. by rewrite /states_123 /final_state /=. qed.

lemma leaf_123_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 123) (states_123 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 0 2156050
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_15_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 120 2156050 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 30 1 3250154
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_30 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_30_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 120 122 3250154 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 61 1 1879878
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_61 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_61_1.
have Efinal : edge_contract 8380417 2 1 122 123 1879878
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 122 123 1879878
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 123 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_123 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 122 123 1879878 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 123).
have T7 := trace_cons_intro 8380417 1 (2,1,1879878) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122) (slice (SourceRefinement_MLDSAAdapter.observe out) 123) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3250154) [(2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122) [slice (SourceRefinement_MLDSAAdapter.observe out) 123] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,2156050) [(2,2,3250154); (2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 123] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,2156050); (2,2,3250154); (2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 123] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 123] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 123] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 123] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,2156050); (2,2,3250154); (2,1,1879878)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 122; slice (SourceRefinement_MLDSAAdapter.observe out) 123] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_123 /states_123 /=.
qed.

(* CONTROL: LEAF_COORDINATE_123 *)
lemma leaf_123_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (123+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 123 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 123)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 123) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 123) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 123 SourceRefinement_MLDSAAdapter.leaf_index_123.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_123_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_123 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_123 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 123) 256 (SplitTree_MLDSAData.path 123)
    (states_123 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 123) 256
  (SplitTree_MLDSAData.path 123) (states_123 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_124 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124;
   slice (SourceRefinement_MLDSAAdapter.observe out) 124].

lemma path_shape_124 : SplitTree_MLDSAData.path 124 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,7561656)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_124 /=. qed.

lemma states_first_124 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_124 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_124 /first_state /slice /=. qed.

lemma states_last_124 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_124 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 124.
proof. by rewrite /states_124 /final_state /=. qed.

lemma leaf_124_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 124) (states_124 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 1 6224367
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_15_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 124 6224367 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 31 0 3258457
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_31_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 124 124 3258457 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 62 0 7561656
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_62 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_62_0.
have Efinal : edge_contract 8380417 2 1 124 124 7561656
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 124 124 7561656
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 124 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_124 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 124 124 7561656 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 124).
have T7 := trace_cons_intro 8380417 1 (2,1,7561656) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124) (slice (SourceRefinement_MLDSAAdapter.observe out) 124) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3258457) [(2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124) [slice (SourceRefinement_MLDSAAdapter.observe out) 124] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6224367) [(2,2,3258457); (2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 124] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,6224367); (2,2,3258457); (2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 124] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 124] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 124] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 124] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,7561656)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 124] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_124 /states_124 /=.
qed.

(* CONTROL: LEAF_COORDINATE_124 *)
lemma leaf_124_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (124+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 124 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 124)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 124) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 124) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 124 SourceRefinement_MLDSAAdapter.leaf_index_124.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_124_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_124 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_124 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 124) 256 (SplitTree_MLDSAData.path 124)
    (states_124 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 124) 256
  (SplitTree_MLDSAData.path 124) (states_124 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_125 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124;
   slice (SourceRefinement_MLDSAAdapter.observe out) 125].

lemma path_shape_125 : SplitTree_MLDSAData.path 125 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,818761)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_125 /=. qed.

lemma states_first_125 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_125 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_125 /first_state /slice /=. qed.

lemma states_last_125 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_125 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 125.
proof. by rewrite /states_125 /final_state /=. qed.

lemma leaf_125_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 125) (states_125 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 1 6224367
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_15_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 124 6224367 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 31 0 3258457
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_31 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_31_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 124 124 3258457 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 62 1 818761
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_62 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_62_1.
have Efinal : edge_contract 8380417 2 1 124 125 818761
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 124 125 818761
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 125 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_125 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 124 125 818761 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 125).
have T7 := trace_cons_intro 8380417 1 (2,1,818761) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124) (slice (SourceRefinement_MLDSAAdapter.observe out) 125) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3258457) [(2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124) [slice (SourceRefinement_MLDSAAdapter.observe out) 125] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6224367) [(2,2,3258457); (2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 125] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,6224367); (2,2,3258457); (2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 125] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 125] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 125] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 125] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,3258457); (2,1,818761)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 124; slice (SourceRefinement_MLDSAAdapter.observe out) 125] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_125 /states_125 /=.
qed.

(* CONTROL: LEAF_COORDINATE_125 *)
lemma leaf_125_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (125+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 125 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 125)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 125) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 125) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 125 SourceRefinement_MLDSAAdapter.leaf_index_125.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_125_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_125 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_125 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 125) 256 (SplitTree_MLDSAData.path 125)
    (states_125 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 125) 256
  (SplitTree_MLDSAData.path 125) (states_125 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_126 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126;
   slice (SourceRefinement_MLDSAAdapter.observe out) 126].

lemma path_shape_126 : SplitTree_MLDSAData.path 126 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,6201452)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_126 /=. qed.

lemma states_first_126 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_126 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_126 /first_state /slice /=. qed.

lemma states_last_126 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_126 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 126.
proof. by rewrite /states_126 /final_state /=. qed.

lemma leaf_126_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 126) (states_126 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 1 6224367
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_15_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 124 6224367 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 31 1 5121960
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_31_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 124 126 5121960 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 63 0 6201452
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_63 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_63_0.
have Efinal : edge_contract 8380417 2 1 126 126 6201452
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 126 126 6201452
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 126 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_126 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 126 126 6201452 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 126).
have T7 := trace_cons_intro 8380417 1 (2,1,6201452) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126) (slice (SourceRefinement_MLDSAAdapter.observe out) 126) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5121960) [(2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126) [slice (SourceRefinement_MLDSAAdapter.observe out) 126] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6224367) [(2,2,5121960); (2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 126] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,6224367); (2,2,5121960); (2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 126] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 126] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 126] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 126] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,6201452)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 126] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_126 /states_126 /=.
qed.

(* CONTROL: LEAF_COORDINATE_126 *)
lemma leaf_126_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (126+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 126 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 126)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 126) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 126) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 126 SourceRefinement_MLDSAAdapter.leaf_index_126.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_126_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_126 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_126 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 126) 256 (SplitTree_MLDSAData.path 126)
    (states_126 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 126) 256
  (SplitTree_MLDSAData.path 126) (states_126 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_127 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126;
   slice (SourceRefinement_MLDSAAdapter.observe out) 127].

lemma path_shape_127 : SplitTree_MLDSAData.path 127 = [(2,128,4808194); (2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,2178965)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_127 /=. qed.

lemma states_first_127 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_127 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_127 /first_state /slice /=. qed.

lemma states_last_127 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_127 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 127.
proof. by rewrite /states_127 /final_state /=. qed.

lemma leaf_127_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 127) (states_127 trace out).
proof.
move=> Hrelation.
have E0 := SourceRefinement_MLDSAAdapter.edge_0 (nth witness trace 0) (nth witness trace 1) 0 0 4808194
  (SourceRefinement_MLDSAAdapter.trace_stage_0 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_0_0 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_0_0_0.
have C0 := edge_to_coefficient_contract 8380417 2 128 0 0 4808194 1 128
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_0 SourceRefinement_MLDSAAdapter.width_stride_0 E0.
have E1 := SourceRefinement_MLDSAAdapter.edge_1 (nth witness trace 1) (nth witness trace 2) 0 1 4614810
  (SourceRefinement_MLDSAAdapter.trace_stage_1 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_1_0 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_1_0_1.
have C1 := edge_to_coefficient_contract 8380417 2 64 0 64 4614810 1 64
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_1 SourceRefinement_MLDSAAdapter.width_stride_1 E1.
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 1 2883726
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_2_1_1.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 96 2883726 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 3 1 6250525
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_3 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_3_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 96 112 6250525 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 7 1 1335936
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_7 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_7_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 112 120 1335936 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 15 1 6224367
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_15 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_15_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 120 124 6224367 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 31 1 5121960
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_31 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_31_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 124 126 5121960 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 63 1 2178965
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_63 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_63_1.
have Efinal : edge_contract 8380417 2 1 126 127 2178965
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 126 127 2178965
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 127 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_127 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 126 127 2178965 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 127).
have T7 := trace_cons_intro 8380417 1 (2,1,2178965) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126) (slice (SourceRefinement_MLDSAAdapter.observe out) 127) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5121960) [(2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126) [slice (SourceRefinement_MLDSAAdapter.observe out) 127] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6224367) [(2,2,5121960); (2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 127] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1335936) [(2,4,6224367); (2,2,5121960); (2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 127] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,6250525) [(2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 127] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,2883726) [(2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 127] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 127] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,2883726); (2,16,6250525); (2,8,1335936); (2,4,6224367); (2,2,5121960); (2,1,2178965)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 96; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 112; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 120; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 124; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 126; slice (SourceRefinement_MLDSAAdapter.observe out) 127] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_127 /states_127 /=.
qed.

(* CONTROL: LEAF_COORDINATE_127 *)
lemma leaf_127_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (127+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 127 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 127)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 127) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 127) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 127 SourceRefinement_MLDSAAdapter.leaf_index_127.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_127_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_127 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_127 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 127) 256 (SplitTree_MLDSAData.path 127)
    (states_127 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 127) 256
  (SplitTree_MLDSAData.path 127) (states_127 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_96_128_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 96<=k<128 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=96) => E96.
+ rewrite E96 /=; exact (leaf_96_refinement ap out trace Hrelation).
case (k=97) => E97.
+ rewrite E97 /=; exact (leaf_97_refinement ap out trace Hrelation).
case (k=98) => E98.
+ rewrite E98 /=; exact (leaf_98_refinement ap out trace Hrelation).
case (k=99) => E99.
+ rewrite E99 /=; exact (leaf_99_refinement ap out trace Hrelation).
case (k=100) => E100.
+ rewrite E100 /=; exact (leaf_100_refinement ap out trace Hrelation).
case (k=101) => E101.
+ rewrite E101 /=; exact (leaf_101_refinement ap out trace Hrelation).
case (k=102) => E102.
+ rewrite E102 /=; exact (leaf_102_refinement ap out trace Hrelation).
case (k=103) => E103.
+ rewrite E103 /=; exact (leaf_103_refinement ap out trace Hrelation).
case (k=104) => E104.
+ rewrite E104 /=; exact (leaf_104_refinement ap out trace Hrelation).
case (k=105) => E105.
+ rewrite E105 /=; exact (leaf_105_refinement ap out trace Hrelation).
case (k=106) => E106.
+ rewrite E106 /=; exact (leaf_106_refinement ap out trace Hrelation).
case (k=107) => E107.
+ rewrite E107 /=; exact (leaf_107_refinement ap out trace Hrelation).
case (k=108) => E108.
+ rewrite E108 /=; exact (leaf_108_refinement ap out trace Hrelation).
case (k=109) => E109.
+ rewrite E109 /=; exact (leaf_109_refinement ap out trace Hrelation).
case (k=110) => E110.
+ rewrite E110 /=; exact (leaf_110_refinement ap out trace Hrelation).
case (k=111) => E111.
+ rewrite E111 /=; exact (leaf_111_refinement ap out trace Hrelation).
case (k=112) => E112.
+ rewrite E112 /=; exact (leaf_112_refinement ap out trace Hrelation).
case (k=113) => E113.
+ rewrite E113 /=; exact (leaf_113_refinement ap out trace Hrelation).
case (k=114) => E114.
+ rewrite E114 /=; exact (leaf_114_refinement ap out trace Hrelation).
case (k=115) => E115.
+ rewrite E115 /=; exact (leaf_115_refinement ap out trace Hrelation).
case (k=116) => E116.
+ rewrite E116 /=; exact (leaf_116_refinement ap out trace Hrelation).
case (k=117) => E117.
+ rewrite E117 /=; exact (leaf_117_refinement ap out trace Hrelation).
case (k=118) => E118.
+ rewrite E118 /=; exact (leaf_118_refinement ap out trace Hrelation).
case (k=119) => E119.
+ rewrite E119 /=; exact (leaf_119_refinement ap out trace Hrelation).
case (k=120) => E120.
+ rewrite E120 /=; exact (leaf_120_refinement ap out trace Hrelation).
case (k=121) => E121.
+ rewrite E121 /=; exact (leaf_121_refinement ap out trace Hrelation).
case (k=122) => E122.
+ rewrite E122 /=; exact (leaf_122_refinement ap out trace Hrelation).
case (k=123) => E123.
+ rewrite E123 /=; exact (leaf_123_refinement ap out trace Hrelation).
case (k=124) => E124.
+ rewrite E124 /=; exact (leaf_124_refinement ap out trace Hrelation).
case (k=125) => E125.
+ rewrite E125 /=; exact (leaf_125_refinement ap out trace Hrelation).
case (k=126) => E126.
+ rewrite E126 /=; exact (leaf_126_refinement ap out trace Hrelation).
have -> : k=127 by smt().
rewrite /=; exact (leaf_127_refinement ap out trace Hrelation).
qed.
