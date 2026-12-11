require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_128 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe out) 128].

lemma path_shape_128 : SplitTree_MLDSAData.path 128 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,6757063)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_128 /=. qed.

lemma states_first_128 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_128 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_128 /first_state /slice /=. qed.

lemma states_last_128 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_128 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 128.
proof. by rewrite /states_128 /final_state /=. qed.

lemma leaf_128_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 128) (states_128 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 0 3415069
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_16_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 128 3415069 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 32 0 5801164
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_32 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_32_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 128 128 5801164 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 64 0 6757063
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_64 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_64_0.
have Efinal : edge_contract 8380417 2 1 128 128 6757063
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 128 128 6757063
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 128 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_128 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 128 128 6757063 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 128).
have T7 := trace_cons_intro 8380417 1 (2,1,6757063) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128) (slice (SourceRefinement_MLDSAAdapter.observe out) 128) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5801164) [(2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128) [slice (SourceRefinement_MLDSAAdapter.observe out) 128] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3415069) [(2,2,5801164); (2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 128] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,3415069); (2,2,5801164); (2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 128] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 128] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 128] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 128] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,6757063)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 128] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_128 /states_128 /=.
qed.

(* CONTROL: LEAF_COORDINATE_128 *)
lemma leaf_128_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (128+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 128 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 128)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 128) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 128) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 128 SourceRefinement_MLDSAAdapter.leaf_index_128.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_128_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_128 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_128 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 128) 256 (SplitTree_MLDSAData.path 128)
    (states_128 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 128) 256
  (SplitTree_MLDSAData.path 128) (states_128 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_129 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe out) 129].

lemma path_shape_129 : SplitTree_MLDSAData.path 129 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,1623354)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_129 /=. qed.

lemma states_first_129 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_129 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_129 /first_state /slice /=. qed.

lemma states_last_129 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_129 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 129.
proof. by rewrite /states_129 /final_state /=. qed.

lemma leaf_129_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 129) (states_129 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 0 3415069
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_16_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 128 3415069 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 32 0 5801164
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_32 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_32_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 128 128 5801164 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 64 1 1623354
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_64 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_64_1.
have Efinal : edge_contract 8380417 2 1 128 129 1623354
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 128 129 1623354
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 129 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_129 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 128 129 1623354 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 129).
have T7 := trace_cons_intro 8380417 1 (2,1,1623354) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128) (slice (SourceRefinement_MLDSAAdapter.observe out) 129) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5801164) [(2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128) [slice (SourceRefinement_MLDSAAdapter.observe out) 129] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3415069) [(2,2,5801164); (2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 129] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,3415069); (2,2,5801164); (2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 129] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 129] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 129] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 129] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,5801164); (2,1,1623354)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 128; slice (SourceRefinement_MLDSAAdapter.observe out) 129] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_129 /states_129 /=.
qed.

(* CONTROL: LEAF_COORDINATE_129 *)
lemma leaf_129_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (129+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 129 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 129)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 129) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 129) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 129 SourceRefinement_MLDSAAdapter.leaf_index_129.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_129_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_129 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_129 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 129) 256 (SplitTree_MLDSAData.path 129)
    (states_129 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 129) 256
  (SplitTree_MLDSAData.path 129) (states_129 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_130 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130;
   slice (SourceRefinement_MLDSAAdapter.observe out) 130].

lemma path_shape_130 : SplitTree_MLDSAData.path 130 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,2105286)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_130 /=. qed.

lemma states_first_130 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_130 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_130 /first_state /slice /=. qed.

lemma states_last_130 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_130 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 130.
proof. by rewrite /states_130 /final_state /=. qed.

lemma leaf_130_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 130) (states_130 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 0 3415069
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_16_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 128 3415069 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 32 1 2579253
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_32 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_32_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 128 130 2579253 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 65 0 2105286
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_65 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_65_0.
have Efinal : edge_contract 8380417 2 1 130 130 2105286
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 130 130 2105286
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 130 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_130 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 130 130 2105286 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 130).
have T7 := trace_cons_intro 8380417 1 (2,1,2105286) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130) (slice (SourceRefinement_MLDSAAdapter.observe out) 130) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2579253) [(2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130) [slice (SourceRefinement_MLDSAAdapter.observe out) 130] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3415069) [(2,2,2579253); (2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 130] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,3415069); (2,2,2579253); (2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 130] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 130] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 130] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 130] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,2105286)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 130] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_130 /states_130 /=.
qed.

(* CONTROL: LEAF_COORDINATE_130 *)
lemma leaf_130_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (130+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 130 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 130)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 130) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 130) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 130 SourceRefinement_MLDSAAdapter.leaf_index_130.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_130_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_130 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_130 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 130) 256 (SplitTree_MLDSAData.path 130)
    (states_130 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 130) 256
  (SplitTree_MLDSAData.path 130) (states_130 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_131 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130;
   slice (SourceRefinement_MLDSAAdapter.observe out) 131].

lemma path_shape_131 : SplitTree_MLDSAData.path 131 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,6275131)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_131 /=. qed.

lemma states_first_131 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_131 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_131 /first_state /slice /=. qed.

lemma states_last_131 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_131 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 131.
proof. by rewrite /states_131 /final_state /=. qed.

lemma leaf_131_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 131) (states_131 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 0 3415069
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_16_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 128 3415069 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 32 1 2579253
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_32 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_32_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 128 130 2579253 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 65 1 6275131
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_65 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_65_1.
have Efinal : edge_contract 8380417 2 1 130 131 6275131
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 130 131 6275131
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 131 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_131 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 130 131 6275131 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 131).
have T7 := trace_cons_intro 8380417 1 (2,1,6275131) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130) (slice (SourceRefinement_MLDSAAdapter.observe out) 131) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2579253) [(2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130) [slice (SourceRefinement_MLDSAAdapter.observe out) 131] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3415069) [(2,2,2579253); (2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 131] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,3415069); (2,2,2579253); (2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 131] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 131] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 131] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 131] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,3415069); (2,2,2579253); (2,1,6275131)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 130; slice (SourceRefinement_MLDSAAdapter.observe out) 131] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_131 /states_131 /=.
qed.

(* CONTROL: LEAF_COORDINATE_131 *)
lemma leaf_131_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (131+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 131 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 131)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 131) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 131) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 131 SourceRefinement_MLDSAAdapter.leaf_index_131.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_131_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_131 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_131 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 131) 256 (SplitTree_MLDSAData.path 131)
    (states_131 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 131) 256
  (SplitTree_MLDSAData.path 131) (states_131 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_132 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132;
   slice (SourceRefinement_MLDSAAdapter.observe out) 132].

lemma path_shape_132 : SplitTree_MLDSAData.path 132 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,6006015)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_132 /=. qed.

lemma states_first_132 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_132 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_132 /first_state /slice /=. qed.

lemma states_last_132 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_132 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 132.
proof. by rewrite /states_132 /final_state /=. qed.

lemma leaf_132_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 132) (states_132 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 1 4965348
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_16_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 132 4965348 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 33 0 1787943
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_33 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_33_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 132 132 1787943 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 66 0 6006015
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_66 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_66_0.
have Efinal : edge_contract 8380417 2 1 132 132 6006015
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 132 132 6006015
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 132 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_132 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 132 132 6006015 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 132).
have T7 := trace_cons_intro 8380417 1 (2,1,6006015) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132) (slice (SourceRefinement_MLDSAAdapter.observe out) 132) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1787943) [(2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132) [slice (SourceRefinement_MLDSAAdapter.observe out) 132] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4965348) [(2,2,1787943); (2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 132] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,4965348); (2,2,1787943); (2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 132] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 132] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 132] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 132] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,6006015)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 132] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_132 /states_132 /=.
qed.

(* CONTROL: LEAF_COORDINATE_132 *)
lemma leaf_132_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (132+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 132 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 132)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 132) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 132) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 132 SourceRefinement_MLDSAAdapter.leaf_index_132.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_132_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_132 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_132 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 132) 256 (SplitTree_MLDSAData.path 132)
    (states_132 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 132) 256
  (SplitTree_MLDSAData.path 132) (states_132 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_133 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132;
   slice (SourceRefinement_MLDSAAdapter.observe out) 133].

lemma path_shape_133 : SplitTree_MLDSAData.path 133 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,2374402)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_133 /=. qed.

lemma states_first_133 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_133 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_133 /first_state /slice /=. qed.

lemma states_last_133 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_133 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 133.
proof. by rewrite /states_133 /final_state /=. qed.

lemma leaf_133_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 133) (states_133 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 1 4965348
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_16_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 132 4965348 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 33 0 1787943
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_33 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_33_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 132 132 1787943 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 66 1 2374402
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_66 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_66_1.
have Efinal : edge_contract 8380417 2 1 132 133 2374402
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 132 133 2374402
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 133 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_133 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 132 133 2374402 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 133).
have T7 := trace_cons_intro 8380417 1 (2,1,2374402) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132) (slice (SourceRefinement_MLDSAAdapter.observe out) 133) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1787943) [(2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132) [slice (SourceRefinement_MLDSAAdapter.observe out) 133] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4965348) [(2,2,1787943); (2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 133] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,4965348); (2,2,1787943); (2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 133] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 133] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 133] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 133] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,1787943); (2,1,2374402)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 132; slice (SourceRefinement_MLDSAAdapter.observe out) 133] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_133 /states_133 /=.
qed.

(* CONTROL: LEAF_COORDINATE_133 *)
lemma leaf_133_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (133+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 133 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 133)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 133) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 133) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 133 SourceRefinement_MLDSAAdapter.leaf_index_133.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_133_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_133 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_133 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 133) 256 (SplitTree_MLDSAData.path 133)
    (states_133 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 133) 256
  (SplitTree_MLDSAData.path 133) (states_133 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_134 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134;
   slice (SourceRefinement_MLDSAAdapter.observe out) 134].

lemma path_shape_134 : SplitTree_MLDSAData.path 134 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,6346610)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_134 /=. qed.

lemma states_first_134 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_134 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_134 /first_state /slice /=. qed.

lemma states_last_134 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_134 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 134.
proof. by rewrite /states_134 /final_state /=. qed.

lemma leaf_134_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 134) (states_134 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 1 4965348
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_16_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 132 4965348 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 33 1 6592474
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_33 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_33_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 132 134 6592474 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 67 0 6346610
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_67 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_67_0.
have Efinal : edge_contract 8380417 2 1 134 134 6346610
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 134 134 6346610
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 134 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_134 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 134 134 6346610 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 134).
have T7 := trace_cons_intro 8380417 1 (2,1,6346610) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134) (slice (SourceRefinement_MLDSAAdapter.observe out) 134) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6592474) [(2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134) [slice (SourceRefinement_MLDSAAdapter.observe out) 134] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4965348) [(2,2,6592474); (2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 134] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,4965348); (2,2,6592474); (2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 134] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 134] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 134] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 134] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,6346610)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 134] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_134 /states_134 /=.
qed.

(* CONTROL: LEAF_COORDINATE_134 *)
lemma leaf_134_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (134+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 134 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 134)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 134) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 134) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 134 SourceRefinement_MLDSAAdapter.leaf_index_134.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_134_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_134 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_134 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 134) 256 (SplitTree_MLDSAData.path 134)
    (states_134 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 134) 256
  (SplitTree_MLDSAData.path 134) (states_134 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_135 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134;
   slice (SourceRefinement_MLDSAAdapter.observe out) 135].

lemma path_shape_135 : SplitTree_MLDSAData.path 135 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,2033807)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_135 /=. qed.

lemma states_first_135 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_135 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_135 /first_state /slice /=. qed.

lemma states_last_135 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_135 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 135.
proof. by rewrite /states_135 /final_state /=. qed.

lemma leaf_135_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 135) (states_135 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 0 5152541
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_8_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 128 5152541 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 16 1 4965348
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_16_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 128 132 4965348 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 33 1 6592474
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_33 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_33_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 132 134 6592474 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 67 1 2033807
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_67 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_67_1.
have Efinal : edge_contract 8380417 2 1 134 135 2033807
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 134 135 2033807
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 135 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_135 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 134 135 2033807 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 135).
have T7 := trace_cons_intro 8380417 1 (2,1,2033807) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134) (slice (SourceRefinement_MLDSAAdapter.observe out) 135) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6592474) [(2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134) [slice (SourceRefinement_MLDSAAdapter.observe out) 135] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4965348) [(2,2,6592474); (2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 135] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,5152541) [(2,4,4965348); (2,2,6592474); (2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 135] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 135] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 135] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 135] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,5152541); (2,4,4965348); (2,2,6592474); (2,1,2033807)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 132; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 134; slice (SourceRefinement_MLDSAAdapter.observe out) 135] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_135 /states_135 /=.
qed.

(* CONTROL: LEAF_COORDINATE_135 *)
lemma leaf_135_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (135+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 135 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 135)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 135) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 135) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 135 SourceRefinement_MLDSAAdapter.leaf_index_135.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_135_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_135 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_135 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 135) 256 (SplitTree_MLDSAData.path 135)
    (states_135 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 135) 256
  (SplitTree_MLDSAData.path 135) (states_135 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_136 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe out) 136].

lemma path_shape_136 : SplitTree_MLDSAData.path 136 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,586241)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_136 /=. qed.

lemma states_first_136 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_136 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_136 /first_state /slice /=. qed.

lemma states_last_136 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_136 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 136.
proof. by rewrite /states_136 /final_state /=. qed.

lemma leaf_136_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 136) (states_136 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 0 1759347
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_17_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 136 1759347 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 34 0 5989328
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_34 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_34_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 136 136 5989328 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 68 0 586241
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_68 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_68_0.
have Efinal : edge_contract 8380417 2 1 136 136 586241
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 136 136 586241
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 136 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_136 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 136 136 586241 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 136).
have T7 := trace_cons_intro 8380417 1 (2,1,586241) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136) (slice (SourceRefinement_MLDSAAdapter.observe out) 136) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5989328) [(2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136) [slice (SourceRefinement_MLDSAAdapter.observe out) 136] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1759347) [(2,2,5989328); (2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 136] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,1759347); (2,2,5989328); (2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 136] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 136] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 136] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 136] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,586241)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 136] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_136 /states_136 /=.
qed.

(* CONTROL: LEAF_COORDINATE_136 *)
lemma leaf_136_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (136+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 136 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 136)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 136) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 136) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 136 SourceRefinement_MLDSAAdapter.leaf_index_136.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_136_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_136 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_136 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 136) 256 (SplitTree_MLDSAData.path 136)
    (states_136 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 136) 256
  (SplitTree_MLDSAData.path 136) (states_136 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_137 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe out) 137].

lemma path_shape_137 : SplitTree_MLDSAData.path 137 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,7794176)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_137 /=. qed.

lemma states_first_137 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_137 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_137 /first_state /slice /=. qed.

lemma states_last_137 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_137 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 137.
proof. by rewrite /states_137 /final_state /=. qed.

lemma leaf_137_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 137) (states_137 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 0 1759347
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_17_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 136 1759347 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 34 0 5989328
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_34 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_34_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 136 136 5989328 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 68 1 7794176
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_68 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_68_1.
have Efinal : edge_contract 8380417 2 1 136 137 7794176
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 136 137 7794176
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 137 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_137 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 136 137 7794176 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 137).
have T7 := trace_cons_intro 8380417 1 (2,1,7794176) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136) (slice (SourceRefinement_MLDSAAdapter.observe out) 137) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5989328) [(2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136) [slice (SourceRefinement_MLDSAAdapter.observe out) 137] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1759347) [(2,2,5989328); (2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 137] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,1759347); (2,2,5989328); (2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 137] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 137] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 137] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 137] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,5989328); (2,1,7794176)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 136; slice (SourceRefinement_MLDSAAdapter.observe out) 137] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_137 /states_137 /=.
qed.

(* CONTROL: LEAF_COORDINATE_137 *)
lemma leaf_137_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (137+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 137 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 137)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 137) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 137) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 137 SourceRefinement_MLDSAAdapter.leaf_index_137.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_137_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_137 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_137 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 137) 256 (SplitTree_MLDSAData.path 137)
    (states_137 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 137) 256
  (SplitTree_MLDSAData.path 137) (states_137 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_138 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138;
   slice (SourceRefinement_MLDSAAdapter.observe out) 138].

lemma path_shape_138 : SplitTree_MLDSAData.path 138 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,7200804)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_138 /=. qed.

lemma states_first_138 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_138 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_138 /first_state /slice /=. qed.

lemma states_last_138 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_138 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 138.
proof. by rewrite /states_138 /final_state /=. qed.

lemma leaf_138_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 138) (states_138 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 0 1759347
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_17_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 136 1759347 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 34 1 2391089
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_34 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_34_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 136 138 2391089 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 69 0 7200804
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_69 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_69_0.
have Efinal : edge_contract 8380417 2 1 138 138 7200804
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 138 138 7200804
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 138 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_138 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 138 138 7200804 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 138).
have T7 := trace_cons_intro 8380417 1 (2,1,7200804) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138) (slice (SourceRefinement_MLDSAAdapter.observe out) 138) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2391089) [(2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138) [slice (SourceRefinement_MLDSAAdapter.observe out) 138] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1759347) [(2,2,2391089); (2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 138] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,1759347); (2,2,2391089); (2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 138] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 138] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 138] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 138] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,7200804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 138] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_138 /states_138 /=.
qed.

(* CONTROL: LEAF_COORDINATE_138 *)
lemma leaf_138_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (138+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 138 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 138)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 138) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 138) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 138 SourceRefinement_MLDSAAdapter.leaf_index_138.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_138_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_138 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_138 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 138) 256 (SplitTree_MLDSAData.path 138)
    (states_138 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 138) 256
  (SplitTree_MLDSAData.path 138) (states_138 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_139 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138;
   slice (SourceRefinement_MLDSAAdapter.observe out) 139].

lemma path_shape_139 : SplitTree_MLDSAData.path 139 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,1179613)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_139 /=. qed.

lemma states_first_139 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_139 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_139 /first_state /slice /=. qed.

lemma states_last_139 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_139 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 139.
proof. by rewrite /states_139 /final_state /=. qed.

lemma leaf_139_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 139) (states_139 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 0 1759347
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_17_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 136 1759347 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 34 1 2391089
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_34 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_34_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 136 138 2391089 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 69 1 1179613
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_69 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_69_1.
have Efinal : edge_contract 8380417 2 1 138 139 1179613
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 138 139 1179613
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 139 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_139 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 138 139 1179613 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 139).
have T7 := trace_cons_intro 8380417 1 (2,1,1179613) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138) (slice (SourceRefinement_MLDSAAdapter.observe out) 139) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2391089) [(2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138) [slice (SourceRefinement_MLDSAAdapter.observe out) 139] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1759347) [(2,2,2391089); (2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 139] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,1759347); (2,2,2391089); (2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 139] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 139] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 139] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 139] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,1759347); (2,2,2391089); (2,1,1179613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 138; slice (SourceRefinement_MLDSAAdapter.observe out) 139] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_139 /states_139 /=.
qed.

(* CONTROL: LEAF_COORDINATE_139 *)
lemma leaf_139_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (139+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 139 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 139)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 139) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 139) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 139 SourceRefinement_MLDSAAdapter.leaf_index_139.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_139_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_139 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_139 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 139) 256 (SplitTree_MLDSAData.path 139)
    (states_139 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 139) 256
  (SplitTree_MLDSAData.path 139) (states_139 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_140 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140;
   slice (SourceRefinement_MLDSAAdapter.observe out) 140].

lemma path_shape_140 : SplitTree_MLDSAData.path 140 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,527981)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_140 /=. qed.

lemma states_first_140 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_140 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_140 /first_state /slice /=. qed.

lemma states_last_140 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_140 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 140.
proof. by rewrite /states_140 /final_state /=. qed.

lemma leaf_140_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 140) (states_140 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 1 6621070
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_17_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 140 6621070 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 35 0 6125690
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_35 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_35_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 140 140 6125690 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 70 0 527981
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_70 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_70_0.
have Efinal : edge_contract 8380417 2 1 140 140 527981
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 140 140 527981
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 140 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_140 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 140 140 527981 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 140).
have T7 := trace_cons_intro 8380417 1 (2,1,527981) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140) (slice (SourceRefinement_MLDSAAdapter.observe out) 140) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6125690) [(2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140) [slice (SourceRefinement_MLDSAAdapter.observe out) 140] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6621070) [(2,2,6125690); (2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 140] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,6621070); (2,2,6125690); (2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 140] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 140] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 140] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 140] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,527981)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 140] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_140 /states_140 /=.
qed.

(* CONTROL: LEAF_COORDINATE_140 *)
lemma leaf_140_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (140+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 140 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 140)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 140) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 140) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 140 SourceRefinement_MLDSAAdapter.leaf_index_140.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_140_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_140 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_140 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 140) 256 (SplitTree_MLDSAData.path 140)
    (states_140 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 140) 256
  (SplitTree_MLDSAData.path 140) (states_140 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_141 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140;
   slice (SourceRefinement_MLDSAAdapter.observe out) 141].

lemma path_shape_141 : SplitTree_MLDSAData.path 141 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,7852436)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_141 /=. qed.

lemma states_first_141 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_141 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_141 /first_state /slice /=. qed.

lemma states_last_141 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_141 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 141.
proof. by rewrite /states_141 /final_state /=. qed.

lemma leaf_141_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 141) (states_141 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 1 6621070
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_17_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 140 6621070 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 35 0 6125690
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_35 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_35_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 140 140 6125690 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 70 1 7852436
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_70 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_70_1.
have Efinal : edge_contract 8380417 2 1 140 141 7852436
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 140 141 7852436
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 141 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_141 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 140 141 7852436 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 141).
have T7 := trace_cons_intro 8380417 1 (2,1,7852436) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140) (slice (SourceRefinement_MLDSAAdapter.observe out) 141) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6125690) [(2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140) [slice (SourceRefinement_MLDSAAdapter.observe out) 141] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6621070) [(2,2,6125690); (2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 141] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,6621070); (2,2,6125690); (2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 141] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 141] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 141] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 141] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,6125690); (2,1,7852436)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 140; slice (SourceRefinement_MLDSAAdapter.observe out) 141] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_141 /states_141 /=.
qed.

(* CONTROL: LEAF_COORDINATE_141 *)
lemma leaf_141_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (141+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 141 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 141)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 141) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 141) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 141 SourceRefinement_MLDSAAdapter.leaf_index_141.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_141_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_141 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_141 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 141) 256 (SplitTree_MLDSAData.path 141)
    (states_141 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 141) 256
  (SplitTree_MLDSAData.path 141) (states_141 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_142 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142;
   slice (SourceRefinement_MLDSAAdapter.observe out) 142].

lemma path_shape_142 : SplitTree_MLDSAData.path 142 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,5637006)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_142 /=. qed.

lemma states_first_142 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_142 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_142 /first_state /slice /=. qed.

lemma states_last_142 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_142 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 142.
proof. by rewrite /states_142 /final_state /=. qed.

lemma leaf_142_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 142) (states_142 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 1 6621070
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_17_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 140 6621070 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 35 1 2254727
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_35 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_35_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 140 142 2254727 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 71 0 5637006
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_71 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_71_0.
have Efinal : edge_contract 8380417 2 1 142 142 5637006
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 142 142 5637006
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 142 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_142 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 142 142 5637006 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 142).
have T7 := trace_cons_intro 8380417 1 (2,1,5637006) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142) (slice (SourceRefinement_MLDSAAdapter.observe out) 142) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2254727) [(2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142) [slice (SourceRefinement_MLDSAAdapter.observe out) 142] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6621070) [(2,2,2254727); (2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 142] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,6621070); (2,2,2254727); (2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 142] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 142] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 142] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 142] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,5637006)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 142] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_142 /states_142 /=.
qed.

(* CONTROL: LEAF_COORDINATE_142 *)
lemma leaf_142_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (142+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 142 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 142)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 142) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 142) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 142 SourceRefinement_MLDSAAdapter.leaf_index_142.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_142_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_142 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_142 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 142) 256 (SplitTree_MLDSAData.path 142)
    (states_142 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 142) 256
  (SplitTree_MLDSAData.path 142) (states_142 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_143 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142;
   slice (SourceRefinement_MLDSAAdapter.observe out) 143].

lemma path_shape_143 : SplitTree_MLDSAData.path 143 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,2743411)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_143 /=. qed.

lemma states_first_143 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_143 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_143 /first_state /slice /=. qed.

lemma states_last_143 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_143 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 143.
proof. by rewrite /states_143 /final_state /=. qed.

lemma leaf_143_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 143) (states_143 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 0 3764867
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_4_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 128 3764867 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 8 1 3227876
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_8_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 128 136 3227876 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 17 1 6621070
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_17_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 136 140 6621070 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 35 1 2254727
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_35 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_35_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 140 142 2254727 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 71 1 2743411
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_71 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_71_1.
have Efinal : edge_contract 8380417 2 1 142 143 2743411
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 142 143 2743411
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 143 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_143 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 142 143 2743411 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 143).
have T7 := trace_cons_intro 8380417 1 (2,1,2743411) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142) (slice (SourceRefinement_MLDSAAdapter.observe out) 143) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2254727) [(2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142) [slice (SourceRefinement_MLDSAAdapter.observe out) 143] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,6621070) [(2,2,2254727); (2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 143] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3227876) [(2,4,6621070); (2,2,2254727); (2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 143] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,3764867) [(2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 143] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 143] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 143] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,3764867); (2,8,3227876); (2,4,6621070); (2,2,2254727); (2,1,2743411)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 136; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 140; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 142; slice (SourceRefinement_MLDSAAdapter.observe out) 143] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_143 /states_143 /=.
qed.

(* CONTROL: LEAF_COORDINATE_143 *)
lemma leaf_143_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (143+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 143 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 143)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 143) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 143) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 143 SourceRefinement_MLDSAAdapter.leaf_index_143.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_143_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_143 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_143 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 143) 256 (SplitTree_MLDSAData.path 143)
    (states_143 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 143) 256
  (SplitTree_MLDSAData.path 143) (states_143 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_144 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe out) 144].

lemma path_shape_144 : SplitTree_MLDSAData.path 144 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,6903432)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_144 /=. qed.

lemma states_first_144 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_144 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_144 /first_state /slice /=. qed.

lemma states_last_144 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_144 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 144.
proof. by rewrite /states_144 /final_state /=. qed.

lemma leaf_144_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 144) (states_144 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 0 7562881
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_18_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 144 7562881 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 36 0 3482206
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_36 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_36_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 144 144 3482206 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 72 0 6903432
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_72 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_72_0.
have Efinal : edge_contract 8380417 2 1 144 144 6903432
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 144 144 6903432
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 144 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_144 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 144 144 6903432 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 144).
have T7 := trace_cons_intro 8380417 1 (2,1,6903432) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144) (slice (SourceRefinement_MLDSAAdapter.observe out) 144) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3482206) [(2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144) [slice (SourceRefinement_MLDSAAdapter.observe out) 144] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7562881) [(2,2,3482206); (2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 144] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,7562881); (2,2,3482206); (2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 144] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 144] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 144] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 144] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,6903432)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 144] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_144 /states_144 /=.
qed.

(* CONTROL: LEAF_COORDINATE_144 *)
lemma leaf_144_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (144+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 144 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 144)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 144) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 144) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 144 SourceRefinement_MLDSAAdapter.leaf_index_144.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_144_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_144 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_144 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 144) 256 (SplitTree_MLDSAData.path 144)
    (states_144 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 144) 256
  (SplitTree_MLDSAData.path 144) (states_144 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_145 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe out) 145].

lemma path_shape_145 : SplitTree_MLDSAData.path 145 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,1476985)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_145 /=. qed.

lemma states_first_145 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_145 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_145 /first_state /slice /=. qed.

lemma states_last_145 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_145 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 145.
proof. by rewrite /states_145 /final_state /=. qed.

lemma leaf_145_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 145) (states_145 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 0 7562881
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_18_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 144 7562881 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 36 0 3482206
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_36 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_36_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 144 144 3482206 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 72 1 1476985
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_72 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_72_1.
have Efinal : edge_contract 8380417 2 1 144 145 1476985
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 144 145 1476985
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 145 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_145 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 144 145 1476985 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 145).
have T7 := trace_cons_intro 8380417 1 (2,1,1476985) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144) (slice (SourceRefinement_MLDSAAdapter.observe out) 145) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3482206) [(2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144) [slice (SourceRefinement_MLDSAAdapter.observe out) 145] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7562881) [(2,2,3482206); (2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 145] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,7562881); (2,2,3482206); (2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 145] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 145] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 145] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 145] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,3482206); (2,1,1476985)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 144; slice (SourceRefinement_MLDSAAdapter.observe out) 145] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_145 /states_145 /=.
qed.

(* CONTROL: LEAF_COORDINATE_145 *)
lemma leaf_145_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (145+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 145 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 145)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 145) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 145) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 145 SourceRefinement_MLDSAAdapter.leaf_index_145.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_145_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_145 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_145 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 145) 256 (SplitTree_MLDSAData.path 145)
    (states_145 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 145) 256
  (SplitTree_MLDSAData.path 145) (states_145 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_146 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146;
   slice (SourceRefinement_MLDSAAdapter.observe out) 146].

lemma path_shape_146 : SplitTree_MLDSAData.path 146 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,1994046)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_146 /=. qed.

lemma states_first_146 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_146 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_146 /first_state /slice /=. qed.

lemma states_last_146 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_146 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 146.
proof. by rewrite /states_146 /final_state /=. qed.

lemma leaf_146_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 146) (states_146 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 0 7562881
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_18_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 144 7562881 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 36 1 4898211
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_36 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_36_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 144 146 4898211 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 73 0 1994046
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_73 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_73_0.
have Efinal : edge_contract 8380417 2 1 146 146 1994046
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 146 146 1994046
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 146 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_146 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 146 146 1994046 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 146).
have T7 := trace_cons_intro 8380417 1 (2,1,1994046) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146) (slice (SourceRefinement_MLDSAAdapter.observe out) 146) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4898211) [(2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146) [slice (SourceRefinement_MLDSAAdapter.observe out) 146] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7562881) [(2,2,4898211); (2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 146] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,7562881); (2,2,4898211); (2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 146] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 146] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 146] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 146] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,1994046)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 146] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_146 /states_146 /=.
qed.

(* CONTROL: LEAF_COORDINATE_146 *)
lemma leaf_146_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (146+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 146 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 146)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 146) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 146) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 146 SourceRefinement_MLDSAAdapter.leaf_index_146.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_146_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_146 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_146 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 146) 256 (SplitTree_MLDSAData.path 146)
    (states_146 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 146) 256
  (SplitTree_MLDSAData.path 146) (states_146 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_147 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146;
   slice (SourceRefinement_MLDSAAdapter.observe out) 147].

lemma path_shape_147 : SplitTree_MLDSAData.path 147 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,6386371)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_147 /=. qed.

lemma states_first_147 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_147 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_147 /first_state /slice /=. qed.

lemma states_last_147 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_147 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 147.
proof. by rewrite /states_147 /final_state /=. qed.

lemma leaf_147_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 147) (states_147 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 0 7562881
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_18_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 144 7562881 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 36 1 4898211
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_36 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_36_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 144 146 4898211 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 73 1 6386371
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_73 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_73_1.
have Efinal : edge_contract 8380417 2 1 146 147 6386371
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 146 147 6386371
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 147 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_147 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 146 147 6386371 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 147).
have T7 := trace_cons_intro 8380417 1 (2,1,6386371) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146) (slice (SourceRefinement_MLDSAAdapter.observe out) 147) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4898211) [(2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146) [slice (SourceRefinement_MLDSAAdapter.observe out) 147] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7562881) [(2,2,4898211); (2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 147] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,7562881); (2,2,4898211); (2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 147] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 147] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 147] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 147] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,7562881); (2,2,4898211); (2,1,6386371)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 146; slice (SourceRefinement_MLDSAAdapter.observe out) 147] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_147 /states_147 /=.
qed.

(* CONTROL: LEAF_COORDINATE_147 *)
lemma leaf_147_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (147+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 147 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 147)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 147) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 147) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 147 SourceRefinement_MLDSAAdapter.leaf_index_147.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_147_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_147 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_147 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 147) 256 (SplitTree_MLDSAData.path 147)
    (states_147 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 147) 256
  (SplitTree_MLDSAData.path 147) (states_147 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_148 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148;
   slice (SourceRefinement_MLDSAAdapter.observe out) 148].

lemma path_shape_148 : SplitTree_MLDSAData.path 148 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,2491325)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_148 /=. qed.

lemma states_first_148 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_148 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_148 /first_state /slice /=. qed.

lemma states_last_148 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_148 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 148.
proof. by rewrite /states_148 /final_state /=. qed.

lemma leaf_148_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 148) (states_148 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 1 817536
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_18_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 148 817536 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 37 0 4197502
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_37 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_37_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 148 148 4197502 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 74 0 2491325
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_74 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_74_0.
have Efinal : edge_contract 8380417 2 1 148 148 2491325
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 148 148 2491325
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 148 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_148 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 148 148 2491325 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 148).
have T7 := trace_cons_intro 8380417 1 (2,1,2491325) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148) (slice (SourceRefinement_MLDSAAdapter.observe out) 148) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4197502) [(2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148) [slice (SourceRefinement_MLDSAAdapter.observe out) 148] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,817536) [(2,2,4197502); (2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 148] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,817536); (2,2,4197502); (2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 148] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 148] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 148] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 148] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,2491325)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 148] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_148 /states_148 /=.
qed.

(* CONTROL: LEAF_COORDINATE_148 *)
lemma leaf_148_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (148+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 148 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 148)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 148) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 148) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 148 SourceRefinement_MLDSAAdapter.leaf_index_148.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_148_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_148 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_148 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 148) 256 (SplitTree_MLDSAData.path 148)
    (states_148 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 148) 256
  (SplitTree_MLDSAData.path 148) (states_148 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_149 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148;
   slice (SourceRefinement_MLDSAAdapter.observe out) 149].

lemma path_shape_149 : SplitTree_MLDSAData.path 149 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,5889092)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_149 /=. qed.

lemma states_first_149 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_149 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_149 /first_state /slice /=. qed.

lemma states_last_149 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_149 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 149.
proof. by rewrite /states_149 /final_state /=. qed.

lemma leaf_149_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 149) (states_149 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 1 817536
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_18_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 148 817536 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 37 0 4197502
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_37 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_37_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 148 148 4197502 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 74 1 5889092
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_74 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_74_1.
have Efinal : edge_contract 8380417 2 1 148 149 5889092
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 148 149 5889092
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 149 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_149 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 148 149 5889092 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 149).
have T7 := trace_cons_intro 8380417 1 (2,1,5889092) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148) (slice (SourceRefinement_MLDSAAdapter.observe out) 149) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4197502) [(2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148) [slice (SourceRefinement_MLDSAAdapter.observe out) 149] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,817536) [(2,2,4197502); (2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 149] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,817536); (2,2,4197502); (2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 149] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 149] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 149] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 149] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4197502); (2,1,5889092)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 148; slice (SourceRefinement_MLDSAAdapter.observe out) 149] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_149 /states_149 /=.
qed.

(* CONTROL: LEAF_COORDINATE_149 *)
lemma leaf_149_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (149+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 149 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 149)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 149) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 149) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 149 SourceRefinement_MLDSAAdapter.leaf_index_149.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_149_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_149 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_149 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 149) 256 (SplitTree_MLDSAData.path 149)
    (states_149 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 149) 256
  (SplitTree_MLDSAData.path 149) (states_149 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_150 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150;
   slice (SourceRefinement_MLDSAAdapter.observe out) 150].

lemma path_shape_150 : SplitTree_MLDSAData.path 150 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,6987258)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_150 /=. qed.

lemma states_first_150 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_150 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_150 /first_state /slice /=. qed.

lemma states_last_150 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_150 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 150.
proof. by rewrite /states_150 /final_state /=. qed.

lemma leaf_150_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 150) (states_150 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 1 817536
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_18_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 148 817536 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 37 1 4182915
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_37 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_37_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 148 150 4182915 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 75 0 6987258
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_75 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_75_0.
have Efinal : edge_contract 8380417 2 1 150 150 6987258
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 150 150 6987258
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 150 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_150 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 150 150 6987258 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 150).
have T7 := trace_cons_intro 8380417 1 (2,1,6987258) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150) (slice (SourceRefinement_MLDSAAdapter.observe out) 150) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4182915) [(2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150) [slice (SourceRefinement_MLDSAAdapter.observe out) 150] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,817536) [(2,2,4182915); (2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 150] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,817536); (2,2,4182915); (2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 150] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 150] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 150] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 150] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,6987258)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 150] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_150 /states_150 /=.
qed.

(* CONTROL: LEAF_COORDINATE_150 *)
lemma leaf_150_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (150+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 150 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 150)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 150) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 150) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 150 SourceRefinement_MLDSAAdapter.leaf_index_150.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_150_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_150 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_150 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 150) 256 (SplitTree_MLDSAData.path 150)
    (states_150 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 150) 256
  (SplitTree_MLDSAData.path 150) (states_150 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_151 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150;
   slice (SourceRefinement_MLDSAAdapter.observe out) 151].

lemma path_shape_151 : SplitTree_MLDSAData.path 151 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,1393159)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_151 /=. qed.

lemma states_first_151 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_151 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_151 /first_state /slice /=. qed.

lemma states_last_151 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_151 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 151.
proof. by rewrite /states_151 /final_state /=. qed.

lemma leaf_151_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 151) (states_151 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 0 1714295
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_9_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 144 1714295 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 18 1 817536
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_18_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 144 148 817536 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 37 1 4182915
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_37 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_37_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 148 150 4182915 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 75 1 1393159
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_75 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_75_1.
have Efinal : edge_contract 8380417 2 1 150 151 1393159
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 150 151 1393159
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 151 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_151 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 150 151 1393159 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 151).
have T7 := trace_cons_intro 8380417 1 (2,1,1393159) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150) (slice (SourceRefinement_MLDSAAdapter.observe out) 151) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,4182915) [(2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150) [slice (SourceRefinement_MLDSAAdapter.observe out) 151] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,817536) [(2,2,4182915); (2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 151] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,1714295) [(2,4,817536); (2,2,4182915); (2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 151] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 151] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 151] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 151] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,1714295); (2,4,817536); (2,2,4182915); (2,1,1393159)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 148; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 150; slice (SourceRefinement_MLDSAAdapter.observe out) 151] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_151 /states_151 /=.
qed.

(* CONTROL: LEAF_COORDINATE_151 *)
lemma leaf_151_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (151+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 151 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 151)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 151) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 151) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 151 SourceRefinement_MLDSAAdapter.leaf_index_151.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_151_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_151 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_151 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 151) 256 (SplitTree_MLDSAData.path 151)
    (states_151 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 151) 256
  (SplitTree_MLDSAData.path 151) (states_151 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_152 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe out) 152].

lemma path_shape_152 : SplitTree_MLDSAData.path 152 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,507927)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_152 /=. qed.

lemma states_first_152 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_152 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_152 /first_state /slice /=. qed.

lemma states_last_152 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_152 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 152.
proof. by rewrite /states_152 /final_state /=. qed.

lemma leaf_152_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 152) (states_152 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 0 4805951
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_19_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 152 4805951 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 38 0 7080401
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_38 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_38_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 152 152 7080401 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 76 0 507927
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_76 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_76_0.
have Efinal : edge_contract 8380417 2 1 152 152 507927
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 152 152 507927
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 152 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_152 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 152 152 507927 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 152).
have T7 := trace_cons_intro 8380417 1 (2,1,507927) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152) (slice (SourceRefinement_MLDSAAdapter.observe out) 152) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7080401) [(2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152) [slice (SourceRefinement_MLDSAAdapter.observe out) 152] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4805951) [(2,2,7080401); (2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 152] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,4805951); (2,2,7080401); (2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 152] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 152] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 152] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 152] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,507927)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 152] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_152 /states_152 /=.
qed.

(* CONTROL: LEAF_COORDINATE_152 *)
lemma leaf_152_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (152+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 152 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 152)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 152) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 152) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 152 SourceRefinement_MLDSAAdapter.leaf_index_152.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_152_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_152 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_152 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 152) 256 (SplitTree_MLDSAData.path 152)
    (states_152 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 152) 256
  (SplitTree_MLDSAData.path 152) (states_152 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_153 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe out) 153].

lemma path_shape_153 : SplitTree_MLDSAData.path 153 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,7872490)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_153 /=. qed.

lemma states_first_153 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_153 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_153 /first_state /slice /=. qed.

lemma states_last_153 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_153 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 153.
proof. by rewrite /states_153 /final_state /=. qed.

lemma leaf_153_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 153) (states_153 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 0 4805951
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_19_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 152 4805951 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 38 0 7080401
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_38 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_38_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 152 152 7080401 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 76 1 7872490
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_76 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_76_1.
have Efinal : edge_contract 8380417 2 1 152 153 7872490
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 152 153 7872490
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 153 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_153 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 152 153 7872490 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 153).
have T7 := trace_cons_intro 8380417 1 (2,1,7872490) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152) (slice (SourceRefinement_MLDSAAdapter.observe out) 153) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7080401) [(2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152) [slice (SourceRefinement_MLDSAAdapter.observe out) 153] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4805951) [(2,2,7080401); (2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 153] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,4805951); (2,2,7080401); (2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 153] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 153] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 153] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 153] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,7080401); (2,1,7872490)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 152; slice (SourceRefinement_MLDSAAdapter.observe out) 153] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_153 /states_153 /=.
qed.

(* CONTROL: LEAF_COORDINATE_153 *)
lemma leaf_153_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (153+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 153 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 153)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 153) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 153) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 153 SourceRefinement_MLDSAAdapter.leaf_index_153.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_153_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_153 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_153 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 153) 256 (SplitTree_MLDSAData.path 153)
    (states_153 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 153) 256
  (SplitTree_MLDSAData.path 153) (states_153 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_154 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154;
   slice (SourceRefinement_MLDSAAdapter.observe out) 154].

lemma path_shape_154 : SplitTree_MLDSAData.path 154 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,7192532)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_154 /=. qed.

lemma states_first_154 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_154 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_154 /first_state /slice /=. qed.

lemma states_last_154 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_154 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 154.
proof. by rewrite /states_154 /final_state /=. qed.

lemma leaf_154_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 154) (states_154 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 0 4805951
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_19_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 152 4805951 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 38 1 1300016
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_38 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_38_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 152 154 1300016 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 77 0 7192532
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_77 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_77_0.
have Efinal : edge_contract 8380417 2 1 154 154 7192532
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 154 154 7192532
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 154 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_154 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 154 154 7192532 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 154).
have T7 := trace_cons_intro 8380417 1 (2,1,7192532) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154) (slice (SourceRefinement_MLDSAAdapter.observe out) 154) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1300016) [(2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154) [slice (SourceRefinement_MLDSAAdapter.observe out) 154] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4805951) [(2,2,1300016); (2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 154] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,4805951); (2,2,1300016); (2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 154] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 154] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 154] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 154] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,7192532)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 154] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_154 /states_154 /=.
qed.

(* CONTROL: LEAF_COORDINATE_154 *)
lemma leaf_154_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (154+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 154 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 154)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 154) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 154) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 154 SourceRefinement_MLDSAAdapter.leaf_index_154.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_154_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_154 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_154 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 154) 256 (SplitTree_MLDSAData.path 154)
    (states_154 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 154) 256
  (SplitTree_MLDSAData.path 154) (states_154 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_155 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154;
   slice (SourceRefinement_MLDSAAdapter.observe out) 155].

lemma path_shape_155 : SplitTree_MLDSAData.path 155 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,1187885)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_155 /=. qed.

lemma states_first_155 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_155 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_155 /first_state /slice /=. qed.

lemma states_last_155 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_155 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 155.
proof. by rewrite /states_155 /final_state /=. qed.

lemma leaf_155_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 155) (states_155 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 0 4805951
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_19_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 152 4805951 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 38 1 1300016
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_38 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_38_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 152 154 1300016 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 77 1 1187885
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_77 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_77_1.
have Efinal : edge_contract 8380417 2 1 154 155 1187885
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 154 155 1187885
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 155 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_155 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 154 155 1187885 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 155).
have T7 := trace_cons_intro 8380417 1 (2,1,1187885) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154) (slice (SourceRefinement_MLDSAAdapter.observe out) 155) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1300016) [(2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154) [slice (SourceRefinement_MLDSAAdapter.observe out) 155] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4805951) [(2,2,1300016); (2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 155] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,4805951); (2,2,1300016); (2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 155] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 155] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 155] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 155] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,4805951); (2,2,1300016); (2,1,1187885)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 154; slice (SourceRefinement_MLDSAAdapter.observe out) 155] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_155 /states_155 /=.
qed.

(* CONTROL: LEAF_COORDINATE_155 *)
lemma leaf_155_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (155+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 155 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 155)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 155) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 155) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 155 SourceRefinement_MLDSAAdapter.leaf_index_155.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_155_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_155 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_155 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 155) 256 (SplitTree_MLDSAData.path 155)
    (states_155 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 155) 256
  (SplitTree_MLDSAData.path 155) (states_155 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_156 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156;
   slice (SourceRefinement_MLDSAAdapter.observe out) 156].

lemma path_shape_156 : SplitTree_MLDSAData.path 156 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,7655613)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_156 /=. qed.

lemma states_first_156 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_156 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_156 /first_state /slice /=. qed.

lemma states_last_156 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_156 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 156.
proof. by rewrite /states_156 /final_state /=. qed.

lemma leaf_156_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 156) (states_156 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 1 3574466
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_19_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 156 3574466 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 39 0 6018354
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_39 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_39_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 156 156 6018354 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 78 0 7655613
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_78 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_78_0.
have Efinal : edge_contract 8380417 2 1 156 156 7655613
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 156 156 7655613
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 156 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_156 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 156 156 7655613 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 156).
have T7 := trace_cons_intro 8380417 1 (2,1,7655613) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156) (slice (SourceRefinement_MLDSAAdapter.observe out) 156) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6018354) [(2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156) [slice (SourceRefinement_MLDSAAdapter.observe out) 156] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3574466) [(2,2,6018354); (2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 156] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,3574466); (2,2,6018354); (2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 156] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 156] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 156] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 156] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,7655613)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 156] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_156 /states_156 /=.
qed.

(* CONTROL: LEAF_COORDINATE_156 *)
lemma leaf_156_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (156+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 156 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 156)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 156) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 156) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 156 SourceRefinement_MLDSAAdapter.leaf_index_156.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_156_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_156 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_156 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 156) 256 (SplitTree_MLDSAData.path 156)
    (states_156 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 156) 256
  (SplitTree_MLDSAData.path 156) (states_156 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_157 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156;
   slice (SourceRefinement_MLDSAAdapter.observe out) 157].

lemma path_shape_157 : SplitTree_MLDSAData.path 157 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,724804)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_157 /=. qed.

lemma states_first_157 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_157 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_157 /first_state /slice /=. qed.

lemma states_last_157 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_157 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 157.
proof. by rewrite /states_157 /final_state /=. qed.

lemma leaf_157_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 157) (states_157 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 1 3574466
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_19_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 156 3574466 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 39 0 6018354
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_39 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_39_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 156 156 6018354 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 78 1 724804
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_78 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_78_1.
have Efinal : edge_contract 8380417 2 1 156 157 724804
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 156 157 724804
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 157 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_157 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 156 157 724804 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 157).
have T7 := trace_cons_intro 8380417 1 (2,1,724804) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156) (slice (SourceRefinement_MLDSAAdapter.observe out) 157) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6018354) [(2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156) [slice (SourceRefinement_MLDSAAdapter.observe out) 157] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3574466) [(2,2,6018354); (2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 157] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,3574466); (2,2,6018354); (2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 157] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 157] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 157] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 157] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,6018354); (2,1,724804)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 156; slice (SourceRefinement_MLDSAAdapter.observe out) 157] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_157 /states_157 /=.
qed.

(* CONTROL: LEAF_COORDINATE_157 *)
lemma leaf_157_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (157+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 157 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 157)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 157) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 157) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 157 SourceRefinement_MLDSAAdapter.leaf_index_157.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_157_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_157 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_157 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 157) 256 (SplitTree_MLDSAData.path 157)
    (states_157 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 157) 256
  (SplitTree_MLDSAData.path 157) (states_157 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_158 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158;
   slice (SourceRefinement_MLDSAAdapter.observe out) 158].

lemma path_shape_158 : SplitTree_MLDSAData.path 158 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,6545891)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_158 /=. qed.

lemma states_first_158 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_158 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_158 /first_state /slice /=. qed.

lemma states_last_158 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_158 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 158.
proof. by rewrite /states_158 /final_state /=. qed.

lemma leaf_158_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 158) (states_158 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 1 3574466
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_19_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 156 3574466 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 39 1 2362063
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_39 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_39_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 156 158 2362063 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 79 0 6545891
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_79 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_79_0.
have Efinal : edge_contract 8380417 2 1 158 158 6545891
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 158 158 6545891
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 158 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_158 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 158 158 6545891 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 158).
have T7 := trace_cons_intro 8380417 1 (2,1,6545891) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158) (slice (SourceRefinement_MLDSAAdapter.observe out) 158) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2362063) [(2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158) [slice (SourceRefinement_MLDSAAdapter.observe out) 158] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3574466) [(2,2,2362063); (2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 158] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,3574466); (2,2,2362063); (2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 158] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 158] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 158] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 158] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,6545891)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 158] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_158 /states_158 /=.
qed.

(* CONTROL: LEAF_COORDINATE_158 *)
lemma leaf_158_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (158+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 158 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 158)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 158) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 158) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 158 SourceRefinement_MLDSAAdapter.leaf_index_158.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_158_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_158 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_158 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 158) 256 (SplitTree_MLDSAData.path 158)
    (states_158 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 158) 256
  (SplitTree_MLDSAData.path 158) (states_158 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_159 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158;
   slice (SourceRefinement_MLDSAAdapter.observe out) 159].

lemma path_shape_159 : SplitTree_MLDSAData.path 159 = [(2,128,3572223); (2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,1834526)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_159 /=. qed.

lemma states_first_159 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_159 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_159 /first_state /slice /=. qed.

lemma states_last_159 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_159 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 159.
proof. by rewrite /states_159 /final_state /=. qed.

lemma leaf_159_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 159) (states_159 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 2 0 5234739
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_2_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 128 128 5234739 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 4 1 4615550
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_4_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 128 144 4615550 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 9 1 6666122
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_9_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 144 152 6666122 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 19 1 3574466
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_19_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 152 156 3574466 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 39 1 2362063
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_39 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_39_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 156 158 2362063 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 79 1 1834526
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_79 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_79_1.
have Efinal : edge_contract 8380417 2 1 158 159 1834526
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 158 159 1834526
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 159 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_159 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 158 159 1834526 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 159).
have T7 := trace_cons_intro 8380417 1 (2,1,1834526) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158) (slice (SourceRefinement_MLDSAAdapter.observe out) 159) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2362063) [(2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158) [slice (SourceRefinement_MLDSAAdapter.observe out) 159] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3574466) [(2,2,2362063); (2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 159] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,6666122) [(2,4,3574466); (2,2,2362063); (2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 159] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,4615550) [(2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 159] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5234739) [(2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 159] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,3761513) [(2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 159] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,3572223) [(2,64,3761513); (2,32,5234739); (2,16,4615550); (2,8,6666122); (2,4,3574466); (2,2,2362063); (2,1,1834526)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 128) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 128; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 144; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 152; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 156; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 158; slice (SourceRefinement_MLDSAAdapter.observe out) 159] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_159 /states_159 /=.
qed.

(* CONTROL: LEAF_COORDINATE_159 *)
lemma leaf_159_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (159+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 159 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 159)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 159) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 159) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 159 SourceRefinement_MLDSAAdapter.leaf_index_159.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_159_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_159 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_159 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 159) 256 (SplitTree_MLDSAData.path 159)
    (states_159 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 159) 256
  (SplitTree_MLDSAData.path 159) (states_159 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_128_160_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 128<=k<160 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=128) => E128.
+ rewrite E128 /=; exact (leaf_128_refinement ap out trace Hrelation).
case (k=129) => E129.
+ rewrite E129 /=; exact (leaf_129_refinement ap out trace Hrelation).
case (k=130) => E130.
+ rewrite E130 /=; exact (leaf_130_refinement ap out trace Hrelation).
case (k=131) => E131.
+ rewrite E131 /=; exact (leaf_131_refinement ap out trace Hrelation).
case (k=132) => E132.
+ rewrite E132 /=; exact (leaf_132_refinement ap out trace Hrelation).
case (k=133) => E133.
+ rewrite E133 /=; exact (leaf_133_refinement ap out trace Hrelation).
case (k=134) => E134.
+ rewrite E134 /=; exact (leaf_134_refinement ap out trace Hrelation).
case (k=135) => E135.
+ rewrite E135 /=; exact (leaf_135_refinement ap out trace Hrelation).
case (k=136) => E136.
+ rewrite E136 /=; exact (leaf_136_refinement ap out trace Hrelation).
case (k=137) => E137.
+ rewrite E137 /=; exact (leaf_137_refinement ap out trace Hrelation).
case (k=138) => E138.
+ rewrite E138 /=; exact (leaf_138_refinement ap out trace Hrelation).
case (k=139) => E139.
+ rewrite E139 /=; exact (leaf_139_refinement ap out trace Hrelation).
case (k=140) => E140.
+ rewrite E140 /=; exact (leaf_140_refinement ap out trace Hrelation).
case (k=141) => E141.
+ rewrite E141 /=; exact (leaf_141_refinement ap out trace Hrelation).
case (k=142) => E142.
+ rewrite E142 /=; exact (leaf_142_refinement ap out trace Hrelation).
case (k=143) => E143.
+ rewrite E143 /=; exact (leaf_143_refinement ap out trace Hrelation).
case (k=144) => E144.
+ rewrite E144 /=; exact (leaf_144_refinement ap out trace Hrelation).
case (k=145) => E145.
+ rewrite E145 /=; exact (leaf_145_refinement ap out trace Hrelation).
case (k=146) => E146.
+ rewrite E146 /=; exact (leaf_146_refinement ap out trace Hrelation).
case (k=147) => E147.
+ rewrite E147 /=; exact (leaf_147_refinement ap out trace Hrelation).
case (k=148) => E148.
+ rewrite E148 /=; exact (leaf_148_refinement ap out trace Hrelation).
case (k=149) => E149.
+ rewrite E149 /=; exact (leaf_149_refinement ap out trace Hrelation).
case (k=150) => E150.
+ rewrite E150 /=; exact (leaf_150_refinement ap out trace Hrelation).
case (k=151) => E151.
+ rewrite E151 /=; exact (leaf_151_refinement ap out trace Hrelation).
case (k=152) => E152.
+ rewrite E152 /=; exact (leaf_152_refinement ap out trace Hrelation).
case (k=153) => E153.
+ rewrite E153 /=; exact (leaf_153_refinement ap out trace Hrelation).
case (k=154) => E154.
+ rewrite E154 /=; exact (leaf_154_refinement ap out trace Hrelation).
case (k=155) => E155.
+ rewrite E155 /=; exact (leaf_155_refinement ap out trace Hrelation).
case (k=156) => E156.
+ rewrite E156 /=; exact (leaf_156_refinement ap out trace Hrelation).
case (k=157) => E157.
+ rewrite E157 /=; exact (leaf_157_refinement ap out trace Hrelation).
case (k=158) => E158.
+ rewrite E158 /=; exact (leaf_158_refinement ap out trace Hrelation).
have -> : k=159 by smt().
rewrite /=; exact (leaf_159_refinement ap out trace Hrelation).
qed.
