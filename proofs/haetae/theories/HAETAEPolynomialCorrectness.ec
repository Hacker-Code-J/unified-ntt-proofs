(* Polynomial evaluation semantics of the actual eight-stage HAETAE transform. *)
require import AllCore IntDiv List.
require import BArray1024 HpolyTarget HAETAELayer PolynomialBlock.
require import HAETAEFullView.
require HAETAEFullSource.
require import HAETAEFullComposition HAETAEFullCorrectness HAETAEPolynomialBridge.
require import HAETAEEvaluationPoints.
require import HAETAERootWindows0.
require import HAETAERootWindows1.
require import HAETAERootWindows2.
require import HAETAERootWindows3.
require import HAETAERootWindows4.
require import HAETAERootWindows5.
require import HAETAERootWindows6.
require import HAETAERootWindows7.

op polynomial_evaluation (ap out:BArray1024.t) =
  forall k, 0 <= k < 256 =>
    observe out k %% 64513 =
      eval (observe ap) 0 256 (evaluation_point k) %% 64513.

lemma full_relation_polynomial (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out => polynomial_evaluation ap out.
proof.
rewrite /full_relation /polynomial_evaluation.
move=> [Hsize [Hinput [Houtput [S0 [S1 [S2 [S3 [S4 [S5 [S6 [S7 Hbound]]]]]]]]]]] k Hk.
have C0 : coefficient_stage (nth witness trace 0) (nth witness trace 1)
  128 1 (HAETAELayer.roots 0).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S0 b Hb j Hj.
  exact Hpair.
have E0 := stage_evaluation (nth witness trace 0) (nth witness trace 1)
  128 1 k (evaluation_point k) (HAETAELayer.roots 0)
  _ _ Hk C0 (point_power_0 k Hk); first 2 done.
have C1 : coefficient_stage (nth witness trace 1) (nth witness trace 2)
  64 2 (HAETAELayer.roots 1).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S1 b Hb j Hj.
  exact Hpair.
have E1 := stage_evaluation (nth witness trace 1) (nth witness trace 2)
  64 2 k (evaluation_point k) (HAETAELayer.roots 1)
  _ _ Hk C1 (point_power_1 k Hk); first 2 done.
have C2 : coefficient_stage (nth witness trace 2) (nth witness trace 3)
  32 4 (HAETAELayer.roots 3).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S2 b Hb j Hj.
  exact Hpair.
have E2 := stage_evaluation (nth witness trace 2) (nth witness trace 3)
  32 4 k (evaluation_point k) (HAETAELayer.roots 3)
  _ _ Hk C2 (point_power_2 k Hk); first 2 done.
have C3 : coefficient_stage (nth witness trace 3) (nth witness trace 4)
  16 8 (HAETAELayer.roots 7).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S3 b Hb j Hj.
  exact Hpair.
have E3 := stage_evaluation (nth witness trace 3) (nth witness trace 4)
  16 8 k (evaluation_point k) (HAETAELayer.roots 7)
  _ _ Hk C3 (point_power_3 k Hk); first 2 done.
have C4 : coefficient_stage (nth witness trace 4) (nth witness trace 5)
  8 16 (HAETAELayer.roots 15).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S4 b Hb j Hj.
  exact Hpair.
have E4 := stage_evaluation (nth witness trace 4) (nth witness trace 5)
  8 16 k (evaluation_point k) (HAETAELayer.roots 15)
  _ _ Hk C4 (point_power_4 k Hk); first 2 done.
have C5 : coefficient_stage (nth witness trace 5) (nth witness trace 6)
  4 32 (HAETAELayer.roots 31).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S5 b Hb j Hj.
  exact Hpair.
have E5 := stage_evaluation (nth witness trace 5) (nth witness trace 6)
  4 32 k (evaluation_point k) (HAETAELayer.roots 31)
  _ _ Hk C5 (point_power_5 k Hk); first 2 done.
have C6 : coefficient_stage (nth witness trace 6) (nth witness trace 7)
  2 64 (HAETAELayer.roots 63).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S6 b Hb j Hj.
  exact Hpair.
have E6 := stage_evaluation (nth witness trace 6) (nth witness trace 7)
  2 64 k (evaluation_point k) (HAETAELayer.roots 63)
  _ _ Hk C6 (point_power_6 k Hk); first 2 done.
have C7 : coefficient_stage (nth witness trace 7) (nth witness trace 8)
  1 128 (HAETAELayer.roots 127).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S7 b Hb j Hj.
  exact Hpair.
have E7 := stage_evaluation (nth witness trace 7) (nth witness trace 8)
  1 128 k (evaluation_point k) (HAETAELayer.roots 127)
  _ _ Hk C7 (point_power_7 k Hk); first 2 done.
have Hdiv : k %/ 256 = 0 by apply divz_eqP; smt().
move: E0 E1 E2 E3 E4 E5 E6 E7.
rewrite Hinput Houtput Hdiv /= eval_one.
smt().
qed.

lemma full_relation_result (ap out:BArray1024.t) :
  (exists trace, full_relation ap trace out) =>
  polynomial_evaluation ap out /\ HAETAEFullInstances7.Layer7.output_bound out.
proof.
move=> [trace Htrace].
split; first exact (full_relation_polynomial ap out trace Htrace).
by move: Htrace; rewrite /full_relation; smt().
qed.

lemma actual_ntt_polynomial_functional (ap:BArray1024.t) :
  HAETAEFullInstances0.Layer0.input_bound ap =>
  hoare [HpolyTarget.M._poly_ntt : rp=ap ==>
    polynomial_evaluation ap res /\
    HAETAEFullInstances7.Layer7.output_bound res].
proof.
move=> Hinput.
have Hpartial : hoare [HpolyTarget.M._poly_ntt : rp=ap ==>
  exists trace, full_relation ap trace res].
+ by conseq (actual_ntt_staged_total ap Hinput).
conseq Hpartial => //.
move=> &hr _ result Htrace.
exact (full_relation_result ap result Htrace).
qed.

lemma full_view_lossless : islossless HAETAEFullView.full.
proof.
proc.
call full_control_total.
auto.
qed.

lemma actual_ntt_lossless : islossless HpolyTarget.M._poly_ntt.
proof.
by conseq HAETAEFullSource.factor_actual_ntt_full full_view_lossless => /#.
qed.

lemma actual_ntt_polynomial_total (ap:BArray1024.t) :
  HAETAEFullInstances0.Layer0.input_bound ap =>
  phoare [HpolyTarget.M._poly_ntt : rp=ap ==>
    polynomial_evaluation ap res /\
    HAETAEFullInstances7.Layer7.output_bound res] = 1%r.
proof.
move=> Hinput.
by conseq actual_ntt_lossless
  (actual_ntt_polynomial_functional ap Hinput).
qed.
