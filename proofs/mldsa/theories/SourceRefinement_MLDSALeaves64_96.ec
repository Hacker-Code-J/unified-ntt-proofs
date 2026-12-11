require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require SourceRefinement_MLDSAAdapter.
require SplitTree_MLDSAData.
require SplitTree_MLDSAReference.
import Ring.IntID.

op states_64 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe out) 64].

lemma path_shape_64 : SplitTree_MLDSAData.path 64 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4234153)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_64 /=. qed.

lemma states_first_64 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_64 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_64 /first_state /slice /=. qed.

lemma states_last_64 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_64 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 64.
proof. by rewrite /states_64 /final_state /=. qed.

lemma leaf_64_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 64) (states_64 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 0 394148
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_8_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 64 394148 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 16 0 1528066
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_16_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 64 64 1528066 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 32 0 4234153
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_32 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_32_0.
have Efinal : edge_contract 8380417 2 1 64 64 4234153
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 64 64 4234153
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 64 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_64 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 64 64 4234153 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 64).
have T7 := trace_cons_intro 8380417 1 (2,1,4234153) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64) (slice (SourceRefinement_MLDSAAdapter.observe out) 64) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1528066) [(2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64) [slice (SourceRefinement_MLDSAAdapter.observe out) 64] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,394148) [(2,2,1528066); (2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 64] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,394148); (2,2,1528066); (2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 64] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 64] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 64] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 64] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4234153)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 64] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_64 /states_64 /=.
qed.

(* CONTROL: LEAF_COORDINATE_64 *)
lemma leaf_64_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (64+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 64 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 64)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 64) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 64) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 64 SourceRefinement_MLDSAAdapter.leaf_index_64.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_64_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_64 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_64 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 64) 256 (SplitTree_MLDSAData.path 64)
    (states_64 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 64) 256
  (SplitTree_MLDSAData.path 64) (states_64 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_65 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe out) 65].

lemma path_shape_65 : SplitTree_MLDSAData.path 65 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4146264)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_65 /=. qed.

lemma states_first_65 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_65 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_65 /first_state /slice /=. qed.

lemma states_last_65 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_65 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 65.
proof. by rewrite /states_65 /final_state /=. qed.

lemma leaf_65_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 65) (states_65 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 0 394148
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_8_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 64 394148 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 16 0 1528066
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_16 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_16_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 64 64 1528066 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 32 1 4146264
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_32 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_32_1.
have Efinal : edge_contract 8380417 2 1 64 65 4146264
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 64 65 4146264
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 65 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_65 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 64 65 4146264 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 65).
have T7 := trace_cons_intro 8380417 1 (2,1,4146264) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64) (slice (SourceRefinement_MLDSAAdapter.observe out) 65) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1528066) [(2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64) [slice (SourceRefinement_MLDSAAdapter.observe out) 65] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,394148) [(2,2,1528066); (2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 65] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,394148); (2,2,1528066); (2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 65] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 65] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 65] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 65] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,1528066); (2,1,4146264)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 64; slice (SourceRefinement_MLDSAAdapter.observe out) 65] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_65 /states_65 /=.
qed.

(* CONTROL: LEAF_COORDINATE_65 *)
lemma leaf_65_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (65+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 65 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 65)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 65) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 65) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 65 SourceRefinement_MLDSAAdapter.leaf_index_65.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_65_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_65 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_65 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 65) 256 (SplitTree_MLDSAData.path 65)
    (states_65 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 65) 256
  (SplitTree_MLDSAData.path 65) (states_65 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_66 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66;
   slice (SourceRefinement_MLDSAAdapter.observe out) 66].

lemma path_shape_66 : SplitTree_MLDSAData.path 66 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,6607829)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_66 /=. qed.

lemma states_first_66 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_66 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_66 /first_state /slice /=. qed.

lemma states_last_66 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_66 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 66.
proof. by rewrite /states_66 /final_state /=. qed.

lemma leaf_66_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 66) (states_66 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 0 394148
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_8_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 64 394148 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 16 1 6852351
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_16_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 64 66 6852351 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 33 0 6607829
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_33 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_33_0.
have Efinal : edge_contract 8380417 2 1 66 66 6607829
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 66 66 6607829
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 66 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_66 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 66 66 6607829 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 66).
have T7 := trace_cons_intro 8380417 1 (2,1,6607829) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66) (slice (SourceRefinement_MLDSAAdapter.observe out) 66) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6852351) [(2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66) [slice (SourceRefinement_MLDSAAdapter.observe out) 66] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,394148) [(2,2,6852351); (2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 66] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,394148); (2,2,6852351); (2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 66] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 66] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 66] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 66] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,6607829)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 66] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_66 /states_66 /=.
qed.

(* CONTROL: LEAF_COORDINATE_66 *)
lemma leaf_66_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (66+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 66 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 66)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 66) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 66) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 66 SourceRefinement_MLDSAAdapter.leaf_index_66.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_66_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_66 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_66 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 66) 256 (SplitTree_MLDSAData.path 66)
    (states_66 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 66) 256
  (SplitTree_MLDSAData.path 66) (states_66 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_67 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66;
   slice (SourceRefinement_MLDSAAdapter.observe out) 67].

lemma path_shape_67 : SplitTree_MLDSAData.path 67 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,1772588)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_67 /=. qed.

lemma states_first_67 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_67 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_67 /first_state /slice /=. qed.

lemma states_last_67 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_67 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 67.
proof. by rewrite /states_67 /final_state /=. qed.

lemma leaf_67_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 67) (states_67 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 0 394148
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_8_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 64 394148 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 16 1 6852351
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_16 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_16_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 64 66 6852351 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 33 1 1772588
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_33 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_33_1.
have Efinal : edge_contract 8380417 2 1 66 67 1772588
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 66 67 1772588
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 67 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_67 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 66 67 1772588 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 67).
have T7 := trace_cons_intro 8380417 1 (2,1,1772588) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66) (slice (SourceRefinement_MLDSAAdapter.observe out) 67) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,6852351) [(2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66) [slice (SourceRefinement_MLDSAAdapter.observe out) 67] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,394148) [(2,2,6852351); (2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 67] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,394148); (2,2,6852351); (2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 67] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 67] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 67] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 67] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,394148); (2,2,6852351); (2,1,1772588)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 66; slice (SourceRefinement_MLDSAAdapter.observe out) 67] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_67 /states_67 /=.
qed.

(* CONTROL: LEAF_COORDINATE_67 *)
lemma leaf_67_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (67+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 67 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 67)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 67) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 67) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 67 SourceRefinement_MLDSAAdapter.leaf_index_67.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_67_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_67 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_67 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 67) 256 (SplitTree_MLDSAData.path 67)
    (states_67 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 67) 256
  (SplitTree_MLDSAData.path 67) (states_67 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_68 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68;
   slice (SourceRefinement_MLDSAAdapter.observe out) 68].

lemma path_shape_68 : SplitTree_MLDSAData.path 68 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,2192938)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_68 /=. qed.

lemma states_first_68 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_68 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_68 /first_state /slice /=. qed.

lemma states_last_68 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_68 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 68.
proof. by rewrite /states_68 /final_state /=. qed.

lemma leaf_68_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 68) (states_68 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 1 7986269
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_8_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 68 7986269 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 17 0 482649
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_17_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 68 68 482649 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 34 0 2192938
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_34 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_34_0.
have Efinal : edge_contract 8380417 2 1 68 68 2192938
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 68 68 2192938
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 68 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_68 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 68 68 2192938 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 68).
have T7 := trace_cons_intro 8380417 1 (2,1,2192938) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68) (slice (SourceRefinement_MLDSAAdapter.observe out) 68) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,482649) [(2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68) [slice (SourceRefinement_MLDSAAdapter.observe out) 68] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7986269) [(2,2,482649); (2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 68] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,7986269); (2,2,482649); (2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 68] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 68] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 68] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 68] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,2192938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 68] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_68 /states_68 /=.
qed.

(* CONTROL: LEAF_COORDINATE_68 *)
lemma leaf_68_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (68+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 68 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 68)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 68) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 68) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 68 SourceRefinement_MLDSAAdapter.leaf_index_68.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_68_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_68 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_68 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 68) 256 (SplitTree_MLDSAData.path 68)
    (states_68 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 68) 256
  (SplitTree_MLDSAData.path 68) (states_68 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_69 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68;
   slice (SourceRefinement_MLDSAAdapter.observe out) 69].

lemma path_shape_69 : SplitTree_MLDSAData.path 69 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,6187479)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_69 /=. qed.

lemma states_first_69 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_69 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_69 /first_state /slice /=. qed.

lemma states_last_69 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_69 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 69.
proof. by rewrite /states_69 /final_state /=. qed.

lemma leaf_69_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 69) (states_69 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 1 7986269
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_8_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 68 7986269 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 17 0 482649
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_17 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_17_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 68 68 482649 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 34 1 6187479
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_34 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_34_1.
have Efinal : edge_contract 8380417 2 1 68 69 6187479
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 68 69 6187479
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 69 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_69 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 68 69 6187479 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 69).
have T7 := trace_cons_intro 8380417 1 (2,1,6187479) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68) (slice (SourceRefinement_MLDSAAdapter.observe out) 69) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,482649) [(2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68) [slice (SourceRefinement_MLDSAAdapter.observe out) 69] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7986269) [(2,2,482649); (2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 69] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,7986269); (2,2,482649); (2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 69] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 69] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 69] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 69] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,482649); (2,1,6187479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 68; slice (SourceRefinement_MLDSAAdapter.observe out) 69] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_69 /states_69 /=.
qed.

(* CONTROL: LEAF_COORDINATE_69 *)
lemma leaf_69_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (69+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 69 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 69)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 69) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 69) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 69 SourceRefinement_MLDSAAdapter.leaf_index_69.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_69_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_69 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_69 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 69) 256 (SplitTree_MLDSAData.path 69)
    (states_69 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 69) 256
  (SplitTree_MLDSAData.path 69) (states_69 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_70 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70;
   slice (SourceRefinement_MLDSAAdapter.observe out) 70].

lemma path_shape_70 : SplitTree_MLDSAData.path 70 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,6653329)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_70 /=. qed.

lemma states_first_70 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_70 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_70 /first_state /slice /=. qed.

lemma states_last_70 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_70 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 70.
proof. by rewrite /states_70 /final_state /=. qed.

lemma leaf_70_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 70) (states_70 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 1 7986269
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_8_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 68 7986269 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 17 1 7897768
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_17_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 68 70 7897768 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 35 0 6653329
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_35 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_35_0.
have Efinal : edge_contract 8380417 2 1 70 70 6653329
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 70 70 6653329
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 70 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_70 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 70 70 6653329 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 70).
have T7 := trace_cons_intro 8380417 1 (2,1,6653329) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70) (slice (SourceRefinement_MLDSAAdapter.observe out) 70) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7897768) [(2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70) [slice (SourceRefinement_MLDSAAdapter.observe out) 70] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7986269) [(2,2,7897768); (2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 70] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,7986269); (2,2,7897768); (2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 70] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 70] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 70] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 70] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,6653329)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 70] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_70 /states_70 /=.
qed.

(* CONTROL: LEAF_COORDINATE_70 *)
lemma leaf_70_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (70+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 70 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 70)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 70) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 70) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 70 SourceRefinement_MLDSAAdapter.leaf_index_70.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_70_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_70 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_70 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 70) 256 (SplitTree_MLDSAData.path 70)
    (states_70 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 70) 256
  (SplitTree_MLDSAData.path 70) (states_70 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_71 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70;
   slice (SourceRefinement_MLDSAAdapter.observe out) 71].

lemma path_shape_71 : SplitTree_MLDSAData.path 71 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,1727088)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_71 /=. qed.

lemma states_first_71 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_71 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_71 /first_state /slice /=. qed.

lemma states_last_71 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_71 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 71.
proof. by rewrite /states_71 /final_state /=. qed.

lemma leaf_71_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 71) (states_71 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 0 4855975
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_4_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 64 4855975 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 8 1 7986269
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_8 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_8_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 64 68 7986269 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 17 1 7897768
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_17 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_17_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 68 70 7897768 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 35 1 1727088
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_35 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_35_1.
have Efinal : edge_contract 8380417 2 1 70 71 1727088
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 70 71 1727088
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 71 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_71 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 70 71 1727088 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 71).
have T7 := trace_cons_intro 8380417 1 (2,1,1727088) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70) (slice (SourceRefinement_MLDSAAdapter.observe out) 71) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7897768) [(2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70) [slice (SourceRefinement_MLDSAAdapter.observe out) 71] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7986269) [(2,2,7897768); (2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 71] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,4855975) [(2,4,7986269); (2,2,7897768); (2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 71] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 71] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 71] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 71] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,4855975); (2,4,7986269); (2,2,7897768); (2,1,1727088)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 68; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 70; slice (SourceRefinement_MLDSAAdapter.observe out) 71] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_71 /states_71 /=.
qed.

(* CONTROL: LEAF_COORDINATE_71 *)
lemma leaf_71_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (71+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 71 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 71)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 71) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 71) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 71 SourceRefinement_MLDSAAdapter.leaf_index_71.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_71_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_71 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_71 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 71) 256 (SplitTree_MLDSAData.path 71)
    (states_71 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 71) 256
  (SplitTree_MLDSAData.path 71) (states_71 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_72 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe out) 72].

lemma path_shape_72 : SplitTree_MLDSAData.path 72 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,2387513)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_72 /=. qed.

lemma states_first_72 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_72 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_72 /first_state /slice /=. qed.

lemma states_last_72 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_72 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 72.
proof. by rewrite /states_72 /final_state /=. qed.

lemma leaf_72_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 72) (states_72 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 0 928749
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_9_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 72 928749 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 18 0 1148858
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_18_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 72 72 1148858 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 36 0 2387513
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_36 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_36_0.
have Efinal : edge_contract 8380417 2 1 72 72 2387513
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 72 72 2387513
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 72 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_72 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 72 72 2387513 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 72).
have T7 := trace_cons_intro 8380417 1 (2,1,2387513) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72) (slice (SourceRefinement_MLDSAAdapter.observe out) 72) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1148858) [(2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72) [slice (SourceRefinement_MLDSAAdapter.observe out) 72] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,928749) [(2,2,1148858); (2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 72] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,928749); (2,2,1148858); (2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 72] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 72] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 72] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 72] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,2387513)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 72] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_72 /states_72 /=.
qed.

(* CONTROL: LEAF_COORDINATE_72 *)
lemma leaf_72_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (72+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 72 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 72)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 72) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 72) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 72 SourceRefinement_MLDSAAdapter.leaf_index_72.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_72_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_72 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_72 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 72) 256 (SplitTree_MLDSAData.path 72)
    (states_72 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 72) 256
  (SplitTree_MLDSAData.path 72) (states_72 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_73 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe out) 73].

lemma path_shape_73 : SplitTree_MLDSAData.path 73 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,5992904)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_73 /=. qed.

lemma states_first_73 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_73 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_73 /first_state /slice /=. qed.

lemma states_last_73 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_73 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 73.
proof. by rewrite /states_73 /final_state /=. qed.

lemma leaf_73_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 73) (states_73 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 0 928749
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_9_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 72 928749 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 18 0 1148858
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_18 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_18_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 72 72 1148858 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 36 1 5992904
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_36 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_36_1.
have Efinal : edge_contract 8380417 2 1 72 73 5992904
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 72 73 5992904
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 73 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_73 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 72 73 5992904 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 73).
have T7 := trace_cons_intro 8380417 1 (2,1,5992904) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72) (slice (SourceRefinement_MLDSAAdapter.observe out) 73) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,1148858) [(2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72) [slice (SourceRefinement_MLDSAAdapter.observe out) 73] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,928749) [(2,2,1148858); (2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 73] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,928749); (2,2,1148858); (2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 73] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 73] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 73] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 73] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,1148858); (2,1,5992904)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 72; slice (SourceRefinement_MLDSAAdapter.observe out) 73] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_73 /states_73 /=.
qed.

(* CONTROL: LEAF_COORDINATE_73 *)
lemma leaf_73_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (73+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 73 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 73)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 73) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 73) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 73 SourceRefinement_MLDSAAdapter.leaf_index_73.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_73_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_73 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_73 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 73) 256 (SplitTree_MLDSAData.path 73)
    (states_73 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 73) 256
  (SplitTree_MLDSAData.path 73) (states_73 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_74 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74;
   slice (SourceRefinement_MLDSAAdapter.observe out) 74].

lemma path_shape_74 : SplitTree_MLDSAData.path 74 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,4768667)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_74 /=. qed.

lemma states_first_74 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_74 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_74 /first_state /slice /=. qed.

lemma states_last_74 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_74 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 74.
proof. by rewrite /states_74 /final_state /=. qed.

lemma leaf_74_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 74) (states_74 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 0 928749
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_9_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 72 928749 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 18 1 7231559
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_18_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 72 74 7231559 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 37 0 4768667
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_37 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_37_0.
have Efinal : edge_contract 8380417 2 1 74 74 4768667
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 74 74 4768667
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 74 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_74 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 74 74 4768667 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 74).
have T7 := trace_cons_intro 8380417 1 (2,1,4768667) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74) (slice (SourceRefinement_MLDSAAdapter.observe out) 74) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7231559) [(2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74) [slice (SourceRefinement_MLDSAAdapter.observe out) 74] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,928749) [(2,2,7231559); (2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 74] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,928749); (2,2,7231559); (2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 74] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 74] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 74] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 74] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,4768667)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 74] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_74 /states_74 /=.
qed.

(* CONTROL: LEAF_COORDINATE_74 *)
lemma leaf_74_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (74+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 74 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 74)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 74) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 74) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 74 SourceRefinement_MLDSAAdapter.leaf_index_74.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_74_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_74 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_74 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 74) 256 (SplitTree_MLDSAData.path 74)
    (states_74 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 74) 256
  (SplitTree_MLDSAData.path 74) (states_74 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_75 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74;
   slice (SourceRefinement_MLDSAAdapter.observe out) 75].

lemma path_shape_75 : SplitTree_MLDSAData.path 75 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,3611750)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_75 /=. qed.

lemma states_first_75 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_75 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_75 /first_state /slice /=. qed.

lemma states_last_75 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_75 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 75.
proof. by rewrite /states_75 /final_state /=. qed.

lemma leaf_75_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 75) (states_75 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 0 928749
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_9_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 72 928749 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 18 1 7231559
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_18 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_18_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 72 74 7231559 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 37 1 3611750
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_37 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_37_1.
have Efinal : edge_contract 8380417 2 1 74 75 3611750
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 74 75 3611750
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 75 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_75 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 74 75 3611750 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 75).
have T7 := trace_cons_intro 8380417 1 (2,1,3611750) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74) (slice (SourceRefinement_MLDSAAdapter.observe out) 75) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7231559) [(2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74) [slice (SourceRefinement_MLDSAAdapter.observe out) 75] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,928749) [(2,2,7231559); (2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 75] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,928749); (2,2,7231559); (2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 75] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 75] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 75] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 75] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,928749); (2,2,7231559); (2,1,3611750)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 74; slice (SourceRefinement_MLDSAAdapter.observe out) 75] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_75 /states_75 /=.
qed.

(* CONTROL: LEAF_COORDINATE_75 *)
lemma leaf_75_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (75+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 75 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 75)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 75) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 75) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 75 SourceRefinement_MLDSAAdapter.leaf_index_75.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_75_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_75 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_75 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 75) 256 (SplitTree_MLDSAData.path 75)
    (states_75 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 75) 256
  (SplitTree_MLDSAData.path 75) (states_75 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_76 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76;
   slice (SourceRefinement_MLDSAAdapter.observe out) 76].

lemma path_shape_76 : SplitTree_MLDSAData.path 76 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,8111961)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_76 /=. qed.

lemma states_first_76 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_76 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_76 /first_state /slice /=. qed.

lemma states_last_76 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_76 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 76.
proof. by rewrite /states_76 /final_state /=. qed.

lemma leaf_76_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 76) (states_76 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 1 7451668
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_9_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 76 7451668 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 19 0 5418153
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_19_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 76 76 5418153 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 38 0 8111961
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_38 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_38_0.
have Efinal : edge_contract 8380417 2 1 76 76 8111961
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 76 76 8111961
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 76 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_76 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 76 76 8111961 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 76).
have T7 := trace_cons_intro 8380417 1 (2,1,8111961) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76) (slice (SourceRefinement_MLDSAAdapter.observe out) 76) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5418153) [(2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76) [slice (SourceRefinement_MLDSAAdapter.observe out) 76] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7451668) [(2,2,5418153); (2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 76] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,7451668); (2,2,5418153); (2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 76] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 76] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 76] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 76] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,8111961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 76] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_76 /states_76 /=.
qed.

(* CONTROL: LEAF_COORDINATE_76 *)
lemma leaf_76_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (76+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 76 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 76)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 76) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 76) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 76 SourceRefinement_MLDSAAdapter.leaf_index_76.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_76_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_76 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_76 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 76) 256 (SplitTree_MLDSAData.path 76)
    (states_76 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 76) 256
  (SplitTree_MLDSAData.path 76) (states_76 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_77 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76;
   slice (SourceRefinement_MLDSAAdapter.observe out) 77].

lemma path_shape_77 : SplitTree_MLDSAData.path 77 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,268456)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_77 /=. qed.

lemma states_first_77 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_77 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_77 /first_state /slice /=. qed.

lemma states_last_77 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_77 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 77.
proof. by rewrite /states_77 /final_state /=. qed.

lemma leaf_77_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 77) (states_77 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 1 7451668
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_9_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 76 7451668 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 19 0 5418153
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_19 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_19_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 76 76 5418153 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 38 1 268456
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_38 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_38_1.
have Efinal : edge_contract 8380417 2 1 76 77 268456
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 76 77 268456
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 77 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_77 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 76 77 268456 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 77).
have T7 := trace_cons_intro 8380417 1 (2,1,268456) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76) (slice (SourceRefinement_MLDSAAdapter.observe out) 77) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5418153) [(2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76) [slice (SourceRefinement_MLDSAAdapter.observe out) 77] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7451668) [(2,2,5418153); (2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 77] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,7451668); (2,2,5418153); (2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 77] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 77] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 77] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 77] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,5418153); (2,1,268456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 76; slice (SourceRefinement_MLDSAAdapter.observe out) 77] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_77 /states_77 /=.
qed.

(* CONTROL: LEAF_COORDINATE_77 *)
lemma leaf_77_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (77+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 77 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 77)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 77) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 77) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 77 SourceRefinement_MLDSAAdapter.leaf_index_77.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_77_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_77 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_77 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 77) 256 (SplitTree_MLDSAData.path 77)
    (states_77 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 77) 256
  (SplitTree_MLDSAData.path 77) (states_77 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_78 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78;
   slice (SourceRefinement_MLDSAAdapter.observe out) 78].

lemma path_shape_78 : SplitTree_MLDSAData.path 78 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,5199961)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_78 /=. qed.

lemma states_first_78 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_78 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_78 /first_state /slice /=. qed.

lemma states_last_78 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_78 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 78.
proof. by rewrite /states_78 /final_state /=. qed.

lemma leaf_78_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 78) (states_78 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 1 7451668
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_9_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 76 7451668 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 19 1 2962264
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_19_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 76 78 2962264 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 39 0 5199961
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_39 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_39_0.
have Efinal : edge_contract 8380417 2 1 78 78 5199961
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 78 78 5199961
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 78 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_78 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 78 78 5199961 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 78).
have T7 := trace_cons_intro 8380417 1 (2,1,5199961) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78) (slice (SourceRefinement_MLDSAAdapter.observe out) 78) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2962264) [(2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78) [slice (SourceRefinement_MLDSAAdapter.observe out) 78] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7451668) [(2,2,2962264); (2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 78] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,7451668); (2,2,2962264); (2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 78] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 78] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 78] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 78] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,5199961)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 78] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_78 /states_78 /=.
qed.

(* CONTROL: LEAF_COORDINATE_78 *)
lemma leaf_78_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (78+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 78 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 78)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 78) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 78) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 78 SourceRefinement_MLDSAAdapter.leaf_index_78.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_78_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_78 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_78 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 78) 256 (SplitTree_MLDSAData.path 78)
    (states_78 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 78) 256
  (SplitTree_MLDSAData.path 78) (states_78 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_79 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78;
   slice (SourceRefinement_MLDSAAdapter.observe out) 79].

lemma path_shape_79 : SplitTree_MLDSAData.path 79 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,3180456)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_79 /=. qed.

lemma states_first_79 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_79 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_79 /first_state /slice /=. qed.

lemma states_last_79 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_79 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 79.
proof. by rewrite /states_79 /final_state /=. qed.

lemma leaf_79_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 79) (states_79 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 0 2682288
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_3_2_0.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 64 2682288 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 4 1 3524442
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_4 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_4_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 64 72 3524442 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 9 1 7451668
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_9 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_9_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 72 76 7451668 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 19 1 2962264
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_19 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_19_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 76 78 2962264 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 39 1 3180456
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_39 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_39_1.
have Efinal : edge_contract 8380417 2 1 78 79 3180456
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 78 79 3180456
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 79 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_79 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 78 79 3180456 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 79).
have T7 := trace_cons_intro 8380417 1 (2,1,3180456) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78) (slice (SourceRefinement_MLDSAAdapter.observe out) 79) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2962264) [(2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78) [slice (SourceRefinement_MLDSAAdapter.observe out) 79] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7451668) [(2,2,2962264); (2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 79] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,3524442) [(2,4,7451668); (2,2,2962264); (2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 79] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,2682288) [(2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 79] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 79] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 79] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,2682288); (2,8,3524442); (2,4,7451668); (2,2,2962264); (2,1,3180456)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 72; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 76; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 78; slice (SourceRefinement_MLDSAAdapter.observe out) 79] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_79 /states_79 /=.
qed.

(* CONTROL: LEAF_COORDINATE_79 *)
lemma leaf_79_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (79+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 79 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 79)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 79) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 79) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 79 SourceRefinement_MLDSAAdapter.leaf_index_79.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_79_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_79 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_79 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 79) 256 (SplitTree_MLDSAData.path 79)
    (states_79 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 79) 256
  (SplitTree_MLDSAData.path 79) (states_79 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_80 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe out) 80].

lemma path_shape_80 : SplitTree_MLDSAData.path 80 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,3747250)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_80 /=. qed.

lemma states_first_80 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_80 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_80 /first_state /slice /=. qed.

lemma states_last_80 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_80 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 80.
proof. by rewrite /states_80 /final_state /=. qed.

lemma leaf_80_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 80) (states_80 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 0 1095468
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_10_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 80 1095468 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 20 0 7814814
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_20_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 80 80 7814814 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 40 0 3747250
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_40 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_40_0.
have Efinal : edge_contract 8380417 2 1 80 80 3747250
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 80 80 3747250
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 80 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_80 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 80 80 3747250 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 80).
have T7 := trace_cons_intro 8380417 1 (2,1,3747250) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80) (slice (SourceRefinement_MLDSAAdapter.observe out) 80) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7814814) [(2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80) [slice (SourceRefinement_MLDSAAdapter.observe out) 80] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1095468) [(2,2,7814814); (2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 80] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,1095468); (2,2,7814814); (2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 80] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 80] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 80] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 80] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,3747250)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 80] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_80 /states_80 /=.
qed.

(* CONTROL: LEAF_COORDINATE_80 *)
lemma leaf_80_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (80+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 80 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 80)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 80) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 80) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 80 SourceRefinement_MLDSAAdapter.leaf_index_80.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_80_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_80 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_80 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 80) 256 (SplitTree_MLDSAData.path 80)
    (states_80 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 80) 256
  (SplitTree_MLDSAData.path 80) (states_80 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_81 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe out) 81].

lemma path_shape_81 : SplitTree_MLDSAData.path 81 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,4633167)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_81 /=. qed.

lemma states_first_81 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_81 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_81 /first_state /slice /=. qed.

lemma states_last_81 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_81 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 81.
proof. by rewrite /states_81 /final_state /=. qed.

lemma leaf_81_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 81) (states_81 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 0 1095468
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_10_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 80 1095468 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 20 0 7814814
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_20 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_20_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 80 80 7814814 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 40 1 4633167
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_40 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_40_1.
have Efinal : edge_contract 8380417 2 1 80 81 4633167
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 80 81 4633167
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 81 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_81 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 80 81 4633167 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 81).
have T7 := trace_cons_intro 8380417 1 (2,1,4633167) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80) (slice (SourceRefinement_MLDSAAdapter.observe out) 81) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,7814814) [(2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80) [slice (SourceRefinement_MLDSAAdapter.observe out) 81] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1095468) [(2,2,7814814); (2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 81] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,1095468); (2,2,7814814); (2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 81] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 81] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 81] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 81] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,7814814); (2,1,4633167)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 80; slice (SourceRefinement_MLDSAAdapter.observe out) 81] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_81 /states_81 /=.
qed.

(* CONTROL: LEAF_COORDINATE_81 *)
lemma leaf_81_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (81+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 81 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 81)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 81) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 81) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 81 SourceRefinement_MLDSAAdapter.leaf_index_81.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_81_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_81 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_81 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 81) 256 (SplitTree_MLDSAData.path 81)
    (states_81 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 81) 256
  (SplitTree_MLDSAData.path 81) (states_81 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_82 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82;
   slice (SourceRefinement_MLDSAAdapter.observe out) 82].

lemma path_shape_82 : SplitTree_MLDSAData.path 82 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,2296099)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_82 /=. qed.

lemma states_first_82 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_82 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_82 /first_state /slice /=. qed.

lemma states_last_82 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_82 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 82.
proof. by rewrite /states_82 /final_state /=. qed.

lemma leaf_82_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 82) (states_82 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 0 1095468
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_10_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 80 1095468 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 20 1 565603
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_20_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 80 82 565603 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 41 0 2296099
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_41 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_41_0.
have Efinal : edge_contract 8380417 2 1 82 82 2296099
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 82 82 2296099
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 82 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_82 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 82 82 2296099 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 82).
have T7 := trace_cons_intro 8380417 1 (2,1,2296099) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82) (slice (SourceRefinement_MLDSAAdapter.observe out) 82) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,565603) [(2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82) [slice (SourceRefinement_MLDSAAdapter.observe out) 82] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1095468) [(2,2,565603); (2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 82] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,1095468); (2,2,565603); (2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 82] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 82] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 82] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 82] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,2296099)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 82] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_82 /states_82 /=.
qed.

(* CONTROL: LEAF_COORDINATE_82 *)
lemma leaf_82_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (82+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 82 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 82)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 82) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 82) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 82 SourceRefinement_MLDSAAdapter.leaf_index_82.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_82_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_82 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_82 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 82) 256 (SplitTree_MLDSAData.path 82)
    (states_82 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 82) 256
  (SplitTree_MLDSAData.path 82) (states_82 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_83 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82;
   slice (SourceRefinement_MLDSAAdapter.observe out) 83].

lemma path_shape_83 : SplitTree_MLDSAData.path 83 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,6084318)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_83 /=. qed.

lemma states_first_83 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_83 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_83 /first_state /slice /=. qed.

lemma states_last_83 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_83 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 83.
proof. by rewrite /states_83 /final_state /=. qed.

lemma leaf_83_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 83) (states_83 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 0 1095468
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_10_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 80 1095468 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 20 1 565603
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_20 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_20_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 80 82 565603 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 41 1 6084318
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_41 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_41_1.
have Efinal : edge_contract 8380417 2 1 82 83 6084318
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 82 83 6084318
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 83 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_83 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 82 83 6084318 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 83).
have T7 := trace_cons_intro 8380417 1 (2,1,6084318) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82) (slice (SourceRefinement_MLDSAAdapter.observe out) 83) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,565603) [(2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82) [slice (SourceRefinement_MLDSAAdapter.observe out) 83] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,1095468) [(2,2,565603); (2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 83] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,1095468); (2,2,565603); (2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 83] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 83] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 83] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 83] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,1095468); (2,2,565603); (2,1,6084318)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 82; slice (SourceRefinement_MLDSAAdapter.observe out) 83] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_83 /states_83 /=.
qed.

(* CONTROL: LEAF_COORDINATE_83 *)
lemma leaf_83_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (83+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 83 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 83)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 83) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 83) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 83 SourceRefinement_MLDSAAdapter.leaf_index_83.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_83_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_83 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_83 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 83) 256 (SplitTree_MLDSAData.path 83)
    (states_83 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 83) 256
  (SplitTree_MLDSAData.path 83) (states_83 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_84 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84;
   slice (SourceRefinement_MLDSAAdapter.observe out) 84].

lemma path_shape_84 : SplitTree_MLDSAData.path 84 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,1239911)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_84 /=. qed.

lemma states_first_84 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_84 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_84 /first_state /slice /=. qed.

lemma states_last_84 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_84 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 84.
proof. by rewrite /states_84 /final_state /=. qed.

lemma leaf_84_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 84) (states_84 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 1 7284949
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_10_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 84 7284949 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 21 0 169688
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_21_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 84 84 169688 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 42 0 1239911
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_42 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_42_0.
have Efinal : edge_contract 8380417 2 1 84 84 1239911
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 84 84 1239911
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 84 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_84 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 84 84 1239911 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 84).
have T7 := trace_cons_intro 8380417 1 (2,1,1239911) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84) (slice (SourceRefinement_MLDSAAdapter.observe out) 84) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,169688) [(2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84) [slice (SourceRefinement_MLDSAAdapter.observe out) 84] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7284949) [(2,2,169688); (2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 84] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,7284949); (2,2,169688); (2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 84] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 84] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 84] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 84] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,1239911)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 84] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_84 /states_84 /=.
qed.

(* CONTROL: LEAF_COORDINATE_84 *)
lemma leaf_84_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (84+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 84 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 84)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 84) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 84) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 84 SourceRefinement_MLDSAAdapter.leaf_index_84.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_84_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_84 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_84 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 84) 256 (SplitTree_MLDSAData.path 84)
    (states_84 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 84) 256
  (SplitTree_MLDSAData.path 84) (states_84 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_85 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84;
   slice (SourceRefinement_MLDSAAdapter.observe out) 85].

lemma path_shape_85 : SplitTree_MLDSAData.path 85 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,7140506)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_85 /=. qed.

lemma states_first_85 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_85 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_85 /first_state /slice /=. qed.

lemma states_last_85 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_85 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 85.
proof. by rewrite /states_85 /final_state /=. qed.

lemma leaf_85_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 85) (states_85 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 1 7284949
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_10_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 84 7284949 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 21 0 169688
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_21 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_21_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 84 84 169688 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 42 1 7140506
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_42 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_42_1.
have Efinal : edge_contract 8380417 2 1 84 85 7140506
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 84 85 7140506
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 85 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_85 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 84 85 7140506 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 85).
have T7 := trace_cons_intro 8380417 1 (2,1,7140506) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84) (slice (SourceRefinement_MLDSAAdapter.observe out) 85) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,169688) [(2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84) [slice (SourceRefinement_MLDSAAdapter.observe out) 85] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7284949) [(2,2,169688); (2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 85] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,7284949); (2,2,169688); (2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 85] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 85] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 85] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 85] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,169688); (2,1,7140506)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 84; slice (SourceRefinement_MLDSAAdapter.observe out) 85] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_85 /states_85 /=.
qed.

(* CONTROL: LEAF_COORDINATE_85 *)
lemma leaf_85_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (85+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 85 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 85)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 85) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 85) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 85 SourceRefinement_MLDSAAdapter.leaf_index_85.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_85_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_85 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_85 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 85) 256 (SplitTree_MLDSAData.path 85)
    (states_85 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 85) 256
  (SplitTree_MLDSAData.path 85) (states_85 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_86 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86;
   slice (SourceRefinement_MLDSAAdapter.observe out) 86].

lemma path_shape_86 : SplitTree_MLDSAData.path 86 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,4541938)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_86 /=. qed.

lemma states_first_86 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_86 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_86 /first_state /slice /=. qed.

lemma states_last_86 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_86 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 86.
proof. by rewrite /states_86 /final_state /=. qed.

lemma leaf_86_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 86) (states_86 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 1 7284949
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_10_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 84 7284949 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 21 1 8210729
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_21_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 84 86 8210729 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 43 0 4541938
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_43 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_43_0.
have Efinal : edge_contract 8380417 2 1 86 86 4541938
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 86 86 4541938
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 86 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_86 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 86 86 4541938 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 86).
have T7 := trace_cons_intro 8380417 1 (2,1,4541938) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86) (slice (SourceRefinement_MLDSAAdapter.observe out) 86) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8210729) [(2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86) [slice (SourceRefinement_MLDSAAdapter.observe out) 86] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7284949) [(2,2,8210729); (2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 86] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,7284949); (2,2,8210729); (2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 86] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 86] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 86] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 86] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,4541938)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 86] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_86 /states_86 /=.
qed.

(* CONTROL: LEAF_COORDINATE_86 *)
lemma leaf_86_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (86+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 86 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 86)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 86) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 86) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 86 SourceRefinement_MLDSAAdapter.leaf_index_86.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_86_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_86 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_86 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 86) 256 (SplitTree_MLDSAData.path 86)
    (states_86 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 86) 256
  (SplitTree_MLDSAData.path 86) (states_86 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_87 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86;
   slice (SourceRefinement_MLDSAAdapter.observe out) 87].

lemma path_shape_87 : SplitTree_MLDSAData.path 87 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,3838479)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_87 /=. qed.

lemma states_first_87 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_87 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_87 /first_state /slice /=. qed.

lemma states_last_87 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_87 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 87.
proof. by rewrite /states_87 /final_state /=. qed.

lemma leaf_87_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 87) (states_87 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 0 7946292
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_4_5_0.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 80 7946292 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 10 1 7284949
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_10 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_10_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 80 84 7284949 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 21 1 8210729
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_21 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_21_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 84 86 8210729 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 43 1 3838479
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_43 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_43_1.
have Efinal : edge_contract 8380417 2 1 86 87 3838479
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 86 87 3838479
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 87 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_87 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 86 87 3838479 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 87).
have T7 := trace_cons_intro 8380417 1 (2,1,3838479) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86) (slice (SourceRefinement_MLDSAAdapter.observe out) 87) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,8210729) [(2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86) [slice (SourceRefinement_MLDSAAdapter.observe out) 87] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,7284949) [(2,2,8210729); (2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 87] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,7946292) [(2,4,7284949); (2,2,8210729); (2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 87] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 87] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 87] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 87] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,7946292); (2,4,7284949); (2,2,8210729); (2,1,3838479)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 84; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 86; slice (SourceRefinement_MLDSAAdapter.observe out) 87] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_87 /states_87 /=.
qed.

(* CONTROL: LEAF_COORDINATE_87 *)
lemma leaf_87_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (87+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 87 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 87)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 87) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 87) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 87 SourceRefinement_MLDSAAdapter.leaf_index_87.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_87_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_87 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_87 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 87) 256 (SplitTree_MLDSAData.path 87)
    (states_87 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 87) 256
  (SplitTree_MLDSAData.path 87) (states_87 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_88 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe out) 88].

lemma path_shape_88 : SplitTree_MLDSAData.path 88 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,3195676)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_88 /=. qed.

lemma states_first_88 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_88 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_88 /first_state /slice /=. qed.

lemma states_last_88 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_88 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 88.
proof. by rewrite /states_88 /final_state /=. qed.

lemma leaf_88_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 88) (states_88 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 0 4874037
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_11_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 88 4874037 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 22 0 2462444
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_22_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 88 88 2462444 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 44 0 3195676
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_44 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_44_0.
have Efinal : edge_contract 8380417 2 1 88 88 3195676
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 88 88 3195676
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 88 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_88 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 88 88 3195676 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 88).
have T7 := trace_cons_intro 8380417 1 (2,1,3195676) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88) (slice (SourceRefinement_MLDSAAdapter.observe out) 88) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2462444) [(2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88) [slice (SourceRefinement_MLDSAAdapter.observe out) 88] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4874037) [(2,2,2462444); (2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 88] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,4874037); (2,2,2462444); (2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 88] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 88] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 88] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 88] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,3195676)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 88] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_88 /states_88 /=.
qed.

(* CONTROL: LEAF_COORDINATE_88 *)
lemma leaf_88_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (88+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 88 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 88)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 88) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 88) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 88 SourceRefinement_MLDSAAdapter.leaf_index_88.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_88_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_88 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_88 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 88) 256 (SplitTree_MLDSAData.path 88)
    (states_88 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 88) 256
  (SplitTree_MLDSAData.path 88) (states_88 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_89 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe out) 89].

lemma path_shape_89 : SplitTree_MLDSAData.path 89 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,5184741)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_89 /=. qed.

lemma states_first_89 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_89 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_89 /first_state /slice /=. qed.

lemma states_last_89 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_89 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 89.
proof. by rewrite /states_89 /final_state /=. qed.

lemma leaf_89_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 89) (states_89 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 0 4874037
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_11_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 88 4874037 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 22 0 2462444
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_22 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_22_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 88 88 2462444 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 44 1 5184741
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_44 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_44_1.
have Efinal : edge_contract 8380417 2 1 88 89 5184741
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 88 89 5184741
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 89 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_89 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 88 89 5184741 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 89).
have T7 := trace_cons_intro 8380417 1 (2,1,5184741) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88) (slice (SourceRefinement_MLDSAAdapter.observe out) 89) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,2462444) [(2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88) [slice (SourceRefinement_MLDSAAdapter.observe out) 89] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4874037) [(2,2,2462444); (2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 89] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,4874037); (2,2,2462444); (2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 89] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 89] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 89] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 89] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,2462444); (2,1,5184741)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 88; slice (SourceRefinement_MLDSAAdapter.observe out) 89] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_89 /states_89 /=.
qed.

(* CONTROL: LEAF_COORDINATE_89 *)
lemma leaf_89_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (89+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 89 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 89)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 89) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 89) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 89 SourceRefinement_MLDSAAdapter.leaf_index_89.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_89_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_89 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_89 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 89) 256 (SplitTree_MLDSAData.path 89)
    (states_89 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 89) 256
  (SplitTree_MLDSAData.path 89) (states_89 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_90 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90;
   slice (SourceRefinement_MLDSAAdapter.observe out) 90].

lemma path_shape_90 : SplitTree_MLDSAData.path 90 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,2642980)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_90 /=. qed.

lemma states_first_90 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_90 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_90 /first_state /slice /=. qed.

lemma states_last_90 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_90 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 90.
proof. by rewrite /states_90 /final_state /=. qed.

lemma leaf_90_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 90) (states_90 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 0 4874037
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_11_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 88 4874037 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 22 1 5917973
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_22_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 88 90 5917973 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 45 0 2642980
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_45 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_45_0.
have Efinal : edge_contract 8380417 2 1 90 90 2642980
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 90 90 2642980
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 90 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_90 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 90 90 2642980 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 90).
have T7 := trace_cons_intro 8380417 1 (2,1,2642980) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90) (slice (SourceRefinement_MLDSAAdapter.observe out) 90) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5917973) [(2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90) [slice (SourceRefinement_MLDSAAdapter.observe out) 90] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4874037) [(2,2,5917973); (2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 90] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,4874037); (2,2,5917973); (2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 90] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 90] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 90] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 90] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,2642980)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 90] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_90 /states_90 /=.
qed.

(* CONTROL: LEAF_COORDINATE_90 *)
lemma leaf_90_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (90+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 90 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 90)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 90) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 90) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 90 SourceRefinement_MLDSAAdapter.leaf_index_90.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_90_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_90 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_90 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 90) 256 (SplitTree_MLDSAData.path 90)
    (states_90 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 90) 256
  (SplitTree_MLDSAData.path 90) (states_90 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_91 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90;
   slice (SourceRefinement_MLDSAAdapter.observe out) 91].

lemma path_shape_91 : SplitTree_MLDSAData.path 91 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,5737437)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_91 /=. qed.

lemma states_first_91 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_91 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_91 /first_state /slice /=. qed.

lemma states_last_91 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_91 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 91.
proof. by rewrite /states_91 /final_state /=. qed.

lemma leaf_91_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 91) (states_91 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 0 4874037
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_5_11_0.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 88 4874037 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 22 1 5917973
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_22 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_22_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 88 90 5917973 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 45 1 5737437
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_45 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_45_1.
have Efinal : edge_contract 8380417 2 1 90 91 5737437
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 90 91 5737437
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 91 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_91 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 90 91 5737437 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 91).
have T7 := trace_cons_intro 8380417 1 (2,1,5737437) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90) (slice (SourceRefinement_MLDSAAdapter.observe out) 91) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5917973) [(2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90) [slice (SourceRefinement_MLDSAAdapter.observe out) 91] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,4874037) [(2,2,5917973); (2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 91] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,4874037); (2,2,5917973); (2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 91] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 91] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 91] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 91] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,4874037); (2,2,5917973); (2,1,5737437)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 90; slice (SourceRefinement_MLDSAAdapter.observe out) 91] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_91 /states_91 /=.
qed.

(* CONTROL: LEAF_COORDINATE_91 *)
lemma leaf_91_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (91+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 91 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 91)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 91) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 91) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 91 SourceRefinement_MLDSAAdapter.leaf_index_91.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_91_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_91 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_91 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 91) 256 (SplitTree_MLDSAData.path 91)
    (states_91 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 91) 256
  (SplitTree_MLDSAData.path 91) (states_91 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_92 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92;
   slice (SourceRefinement_MLDSAAdapter.observe out) 92].

lemma path_shape_92 : SplitTree_MLDSAData.path 92 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,1254190)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_92 /=. qed.

lemma states_first_92 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_92 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_92 /first_state /slice /=. qed.

lemma states_last_92 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_92 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 92.
proof. by rewrite /states_92 /final_state /=. qed.

lemma leaf_92_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 92) (states_92 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 1 3506380
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_11_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 92 3506380 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 23 0 5046034
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_23_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 92 92 5046034 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 46 0 1254190
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_46 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_46_0.
have Efinal : edge_contract 8380417 2 1 92 92 1254190
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 92 92 1254190
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 92 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_92 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 92 92 1254190 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 92).
have T7 := trace_cons_intro 8380417 1 (2,1,1254190) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92) (slice (SourceRefinement_MLDSAAdapter.observe out) 92) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5046034) [(2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92) [slice (SourceRefinement_MLDSAAdapter.observe out) 92] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3506380) [(2,2,5046034); (2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 92] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,3506380); (2,2,5046034); (2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 92] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 92] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 92] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 92] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,1254190)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 92] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_92 /states_92 /=.
qed.

(* CONTROL: LEAF_COORDINATE_92 *)
lemma leaf_92_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (92+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 92 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 92)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 92) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 92) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 92 SourceRefinement_MLDSAAdapter.leaf_index_92.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_92_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_92 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_92 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 92) 256 (SplitTree_MLDSAData.path 92)
    (states_92 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 92) 256
  (SplitTree_MLDSAData.path 92) (states_92 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_93 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92;
   slice (SourceRefinement_MLDSAAdapter.observe out) 93].

lemma path_shape_93 : SplitTree_MLDSAData.path 93 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,7126227)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_93 /=. qed.

lemma states_first_93 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_93 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_93 /first_state /slice /=. qed.

lemma states_last_93 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_93 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 93.
proof. by rewrite /states_93 /final_state /=. qed.

lemma leaf_93_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 93) (states_93 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 1 3506380
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_11_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 92 3506380 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 23 0 5046034
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_23 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_6_23_0.
have C6 := edge_to_coefficient_contract 8380417 2 2 92 92 5046034 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 46 1 7126227
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_46 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_46_1.
have Efinal : edge_contract 8380417 2 1 92 93 7126227
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 92 93 7126227
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 93 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_93 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 92 93 7126227 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 93).
have T7 := trace_cons_intro 8380417 1 (2,1,7126227) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92) (slice (SourceRefinement_MLDSAAdapter.observe out) 93) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,5046034) [(2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92) [slice (SourceRefinement_MLDSAAdapter.observe out) 93] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3506380) [(2,2,5046034); (2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 93] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,3506380); (2,2,5046034); (2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 93] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 93] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 93] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 93] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,5046034); (2,1,7126227)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 92; slice (SourceRefinement_MLDSAAdapter.observe out) 93] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_93 /states_93 /=.
qed.

(* CONTROL: LEAF_COORDINATE_93 *)
lemma leaf_93_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (93+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 93 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 93)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 93) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 93) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 93 SourceRefinement_MLDSAAdapter.leaf_index_93.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_93_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_93 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_93 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 93) 256 (SplitTree_MLDSAData.path 93)
    (states_93 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 93) 256
  (SplitTree_MLDSAData.path 93) (states_93 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_94 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94;
   slice (SourceRefinement_MLDSAAdapter.observe out) 94].

lemma path_shape_94 : SplitTree_MLDSAData.path 94 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,8368000)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_94 /=. qed.

lemma states_first_94 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_94 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_94 /first_state /slice /=. qed.

lemma states_last_94 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_94 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 94.
proof. by rewrite /states_94 /final_state /=. qed.

lemma leaf_94_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 94) (states_94 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 1 3506380
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_11_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 92 3506380 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 23 1 3334383
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_23_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 92 94 3334383 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 47 0 8368000
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_47 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_7_47_0.
have Efinal : edge_contract 8380417 2 1 94 94 8368000
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 94 94 8368000
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 94 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_94 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 94 94 8368000 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 94).
have T7 := trace_cons_intro 8380417 1 (2,1,8368000) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94) (slice (SourceRefinement_MLDSAAdapter.observe out) 94) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3334383) [(2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94) [slice (SourceRefinement_MLDSAAdapter.observe out) 94] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3506380) [(2,2,3334383); (2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 94] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,3506380); (2,2,3334383); (2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 94] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 94] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 94] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 94] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,8368000)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 94] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_94 /states_94 /=.
qed.

(* CONTROL: LEAF_COORDINATE_94 *)
lemma leaf_94_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (94+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 94 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 94)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 94) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 94) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 94 SourceRefinement_MLDSAAdapter.leaf_index_94.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_94_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_94 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_94 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 94) 256 (SplitTree_MLDSAData.path 94)
    (states_94 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 94) 256
  (SplitTree_MLDSAData.path 94) (states_94 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

op states_95 (trace:BArray1024.t list) (out:BArray1024.t) : (int -> int) list =
  [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92;
   slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94;
   slice (SourceRefinement_MLDSAAdapter.observe out) 95].

lemma path_shape_95 : SplitTree_MLDSAData.path 95 = [(2,128,4808194); (2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,12417)].
proof. by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_95 /=. qed.

lemma states_first_95 (trace:BArray1024.t list) (out:BArray1024.t) :
  first_state (states_95 trace out) = SourceRefinement_MLDSAAdapter.observe (nth witness trace 0).
proof. by rewrite /states_95 /first_state /slice /=. qed.

lemma states_last_95 (trace:BArray1024.t list) (out:BArray1024.t) :
  final_state (states_95 trace out) = slice (SourceRefinement_MLDSAAdapter.observe out) 95.
proof. by rewrite /states_95 /final_state /=. qed.

lemma leaf_95_trace (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  trace_contract 8380417 1 (SplitTree_MLDSAData.path 95) (states_95 trace out).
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
have E2 := SourceRefinement_MLDSAAdapter.edge_2 (nth witness trace 2) (nth witness trace 3) 1 0 5496691
  (SourceRefinement_MLDSAAdapter.trace_stage_2 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_2_1 SourceRefinement_MLDSAAdapter.side_2_0
  SourceRefinement_MLDSAAdapter.root_2_1_0.
have C2 := edge_to_coefficient_contract 8380417 2 32 64 64 5496691 1 32
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_2 SourceRefinement_MLDSAAdapter.width_stride_2 E2.
have E3 := SourceRefinement_MLDSAAdapter.edge_3 (nth witness trace 3) (nth witness trace 4) 2 1 5698129
  (SourceRefinement_MLDSAAdapter.trace_stage_3 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_3_2 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_3_2_1.
have C3 := edge_to_coefficient_contract 8380417 2 16 64 80 5698129 1 16
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_3 SourceRefinement_MLDSAAdapter.width_stride_3 E3.
have E4 := SourceRefinement_MLDSAAdapter.edge_4 (nth witness trace 4) (nth witness trace 5) 5 1 434125
  (SourceRefinement_MLDSAAdapter.trace_stage_4 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_4_5 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_4_5_1.
have C4 := edge_to_coefficient_contract 8380417 2 8 80 88 434125 1 8
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_4 SourceRefinement_MLDSAAdapter.width_stride_4 E4.
have E5 := SourceRefinement_MLDSAAdapter.edge_5 (nth witness trace 5) (nth witness trace 6) 11 1 3506380
  (SourceRefinement_MLDSAAdapter.trace_stage_5 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_5_11 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_5_11_1.
have C5 := edge_to_coefficient_contract 8380417 2 4 88 92 3506380 1 4
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_5 SourceRefinement_MLDSAAdapter.width_stride_5 E5.
have E6 := SourceRefinement_MLDSAAdapter.edge_6 (nth witness trace 6) (nth witness trace 7) 23 1 3334383
  (SourceRefinement_MLDSAAdapter.trace_stage_6 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_6_23 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_6_23_1.
have C6 := edge_to_coefficient_contract 8380417 2 2 92 94 3334383 1 2
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7))
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_6 SourceRefinement_MLDSAAdapter.width_stride_6 E6.
have E7 := SourceRefinement_MLDSAAdapter.edge_7 (nth witness trace 7) (nth witness trace 8) 47 1 12417
  (SourceRefinement_MLDSAAdapter.trace_stage_7 ap out trace Hrelation)
  SourceRefinement_MLDSAAdapter.parent_7_47 SourceRefinement_MLDSAAdapter.side_2_1
  SourceRefinement_MLDSAAdapter.root_7_47_1.
have Efinal : edge_contract 8380417 2 1 94 95 12417
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out).
+ apply (edge_output_congr 8380417 2 1 94 95 12417
    (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe (nth witness trace 8)) (SourceRefinement_MLDSAAdapter.observe out) E7).
  move=> j Hj.
  have Hindex := packed_index 1 256 95 j
    SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.blocks_positive
    SourceRefinement_MLDSAAdapter.leaf_index_95 Hj.
  apply (SourceRefinement_MLDSAAdapter.final_output_congr ap out trace Hrelation); exact Hindex.
have C7 := edge_to_coefficient_contract 8380417 2 1 94 95 12417 1 1
  (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) (SourceRefinement_MLDSAAdapter.observe out)
  SourceRefinement_MLDSAAdapter.stride_positive SourceRefinement_MLDSAAdapter.half_positive_7 SourceRefinement_MLDSAAdapter.width_stride_7 Efinal.
have T8 := trace_singleton 8380417 1 (slice (SourceRefinement_MLDSAAdapter.observe out) 95).
have T7 := trace_cons_intro 8380417 1 (2,1,12417) []
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94) (slice (SourceRefinement_MLDSAAdapter.observe out) 95) [] C7 T8.
have T6 := trace_cons_intro 8380417 1 (2,2,3334383) [(2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94) [slice (SourceRefinement_MLDSAAdapter.observe out) 95] C6 T7.
have T5 := trace_cons_intro 8380417 1 (2,4,3506380) [(2,2,3334383); (2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 95] C5 T6.
have T4 := trace_cons_intro 8380417 1 (2,8,434125) [(2,4,3506380); (2,2,3334383); (2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 95] C4 T5.
have T3 := trace_cons_intro 8380417 1 (2,16,5698129) [(2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 95] C3 T4.
have T2 := trace_cons_intro 8380417 1 (2,32,5496691) [(2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 95] C2 T3.
have T1 := trace_cons_intro 8380417 1 (2,64,4614810) [(2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 95] C1 T2.
have T0 := trace_cons_intro 8380417 1 (2,128,4808194) [(2,64,4614810); (2,32,5496691); (2,16,5698129); (2,8,434125); (2,4,3506380); (2,2,3334383); (2,1,12417)]
  (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 0)) 0) (slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 1)) 0) [slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 2)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 3)) 64; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 4)) 80; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 5)) 88; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 6)) 92; slice (SourceRefinement_MLDSAAdapter.observe (nth witness trace 7)) 94; slice (SourceRefinement_MLDSAAdapter.observe out) 95] C0 T1.
move: T0; by rewrite /SplitTree_MLDSAData.path /SplitTree_MLDSAData.leaf_path_95 /states_95 /=.
qed.

(* CONTROL: LEAF_COORDINATE_95 *)
lemma leaf_95_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out =>
  (forall r, 0<=r<1 =>
    SourceRefinement_MLDSAAdapter.observe out (95+r) %% 8380417 =
      SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) 95 r %% 8380417) /\
  exists corrections, forall x,
    eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
      (x^1-SplitTree_MLDSAData.leaf_value 95)*
        strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value 95) x+
      eval (slice (SourceRefinement_MLDSAAdapter.observe out) 95) 0 1 x+
        8380417*eval corrections 0 1 x.
proof.
move=> Hrelation.
have Hp := SplitTree_MLDSAReference.all_paths_valid 95 SourceRefinement_MLDSAAdapter.leaf_index_95.
rewrite /SplitTree_MLDSAData.q /SplitTree_MLDSAData.blocks in Hp.
have Ht := leaf_95_trace ap out trace Hrelation.
have Hfirst := SourceRefinement_MLDSAAdapter.trace_first ap out trace Hrelation.
have Hfst := states_first_95 trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_95 trace out.
split.
+ move=> r Hr.
  have H := trace_reference 8380417 1 (SplitTree_MLDSAData.leaf_value 95) 256 (SplitTree_MLDSAData.path 95)
    (states_95 trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /SplitTree_MLDSAData.reference /SplitTree_MLDSAData.q /SplitTree_MLDSAData.d /slice.
have H := trace_remainder_witness 8380417 1 (SplitTree_MLDSAData.leaf_value 95) 256
  (SplitTree_MLDSAData.path 95) (states_95 trace out) SourceRefinement_MLDSAAdapter.stride_positive
  SourceRefinement_MLDSAAdapter.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.

lemma leaves_64_96_refinement (ap out:BArray1024.t) (trace:BArray1024.t list) (k:int) :
  SourceComposition_MLDSA.full_relation ap trace out => 64<=k<96 =>
  (forall r, 0<=r<1 => SourceRefinement_MLDSAAdapter.observe out (1*k+r) %% 8380417=
    SplitTree_MLDSAData.reference (SourceRefinement_MLDSAAdapter.observe ap) k r %% 8380417) /\
  exists corrections, forall x, eval (SourceRefinement_MLDSAAdapter.observe ap) 0 256 x =
    (x^1-SplitTree_MLDSAData.leaf_value k)*
      strided_quotient (SourceRefinement_MLDSAAdapter.observe ap) 0 256 1 (SplitTree_MLDSAData.leaf_value k) x+
    eval (slice (SourceRefinement_MLDSAAdapter.observe out) (1*k)) 0 1 x+
      8380417*eval corrections 0 1 x.
proof.
move=> Hrelation [Hlower Hupper].
case (k=64) => E64.
+ rewrite E64 /=; exact (leaf_64_refinement ap out trace Hrelation).
case (k=65) => E65.
+ rewrite E65 /=; exact (leaf_65_refinement ap out trace Hrelation).
case (k=66) => E66.
+ rewrite E66 /=; exact (leaf_66_refinement ap out trace Hrelation).
case (k=67) => E67.
+ rewrite E67 /=; exact (leaf_67_refinement ap out trace Hrelation).
case (k=68) => E68.
+ rewrite E68 /=; exact (leaf_68_refinement ap out trace Hrelation).
case (k=69) => E69.
+ rewrite E69 /=; exact (leaf_69_refinement ap out trace Hrelation).
case (k=70) => E70.
+ rewrite E70 /=; exact (leaf_70_refinement ap out trace Hrelation).
case (k=71) => E71.
+ rewrite E71 /=; exact (leaf_71_refinement ap out trace Hrelation).
case (k=72) => E72.
+ rewrite E72 /=; exact (leaf_72_refinement ap out trace Hrelation).
case (k=73) => E73.
+ rewrite E73 /=; exact (leaf_73_refinement ap out trace Hrelation).
case (k=74) => E74.
+ rewrite E74 /=; exact (leaf_74_refinement ap out trace Hrelation).
case (k=75) => E75.
+ rewrite E75 /=; exact (leaf_75_refinement ap out trace Hrelation).
case (k=76) => E76.
+ rewrite E76 /=; exact (leaf_76_refinement ap out trace Hrelation).
case (k=77) => E77.
+ rewrite E77 /=; exact (leaf_77_refinement ap out trace Hrelation).
case (k=78) => E78.
+ rewrite E78 /=; exact (leaf_78_refinement ap out trace Hrelation).
case (k=79) => E79.
+ rewrite E79 /=; exact (leaf_79_refinement ap out trace Hrelation).
case (k=80) => E80.
+ rewrite E80 /=; exact (leaf_80_refinement ap out trace Hrelation).
case (k=81) => E81.
+ rewrite E81 /=; exact (leaf_81_refinement ap out trace Hrelation).
case (k=82) => E82.
+ rewrite E82 /=; exact (leaf_82_refinement ap out trace Hrelation).
case (k=83) => E83.
+ rewrite E83 /=; exact (leaf_83_refinement ap out trace Hrelation).
case (k=84) => E84.
+ rewrite E84 /=; exact (leaf_84_refinement ap out trace Hrelation).
case (k=85) => E85.
+ rewrite E85 /=; exact (leaf_85_refinement ap out trace Hrelation).
case (k=86) => E86.
+ rewrite E86 /=; exact (leaf_86_refinement ap out trace Hrelation).
case (k=87) => E87.
+ rewrite E87 /=; exact (leaf_87_refinement ap out trace Hrelation).
case (k=88) => E88.
+ rewrite E88 /=; exact (leaf_88_refinement ap out trace Hrelation).
case (k=89) => E89.
+ rewrite E89 /=; exact (leaf_89_refinement ap out trace Hrelation).
case (k=90) => E90.
+ rewrite E90 /=; exact (leaf_90_refinement ap out trace Hrelation).
case (k=91) => E91.
+ rewrite E91 /=; exact (leaf_91_refinement ap out trace Hrelation).
case (k=92) => E92.
+ rewrite E92 /=; exact (leaf_92_refinement ap out trace Hrelation).
case (k=93) => E93.
+ rewrite E93 /=; exact (leaf_93_refinement ap out trace Hrelation).
case (k=94) => E94.
+ rewrite E94 /=; exact (leaf_94_refinement ap out trace Hrelation).
have -> : k=95 by smt().
rewrite /=; exact (leaf_95_refinement ap out trace Hrelation).
qed.
