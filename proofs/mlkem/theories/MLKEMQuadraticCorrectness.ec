(* Actual scalar ML-KEM output as quadratic polynomial remainders. *)
require import AllCore IntDiv List.
require import BArray512 MLKEMRefTarget MLKEMLayer MLKEMFinalReduce.
require import PolynomialBlock QuadraticRemainder MLKEMQuadraticBridge.
require import MLKEMFullView MLKEMFullComposition MLKEMResiduePoints.
require MLKEMFullSource.
require import MLKEMRootWindows0.
require import MLKEMRootWindows1.
require import MLKEMRootWindows2.
require import MLKEMRootWindows3.
require import MLKEMRootWindows4.
require import MLKEMRootWindows5.
require import MLKEMRootWindows6.

op remainder_coefficients (ap out:BArray512.t) =
  forall k parity, 0<=k<128 => 0<=parity<2 =>
    observe out (2*k+parity) %% 3329 =
      component_eval (observe ap) 0 128 parity (residue_point k) %% 3329.

op remainder_witnesses (ap out:BArray512.t) =
  forall k, 0<=k<128 => exists c0 c1, forall x,
    eval (observe ap) 0 256 x =
      (x*x-residue_point k)*
        quadratic_quotient (observe ap) 0 128 (residue_point k) x+
      observe out (2*k)+x*observe out (2*k+1)+3329*(c0+x*c1).

lemma full_relation_remainders (ap out:BArray512.t) (trace:BArray512.t list) :
  full_relation ap trace out => remainder_coefficients ap out.
proof.
rewrite /full_relation /remainder_coefficients.
move=> [Hsize [Hinput [Houtput [S0 [S1 [S2 [S3 [S4 [S5 [S6 [Hraw [Hnorm Hbound]]]]]]]]]]]]
  k parity Hk Hd.
have C0 : coefficient_stage (nth witness trace 0) (nth witness trace 1)
  128 1 (MLKEMLayer.roots 0).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S0 b Hb j Hj.
  exact Hpair.
have E0 := stage_component (nth witness trace 0) (nth witness trace 1)
  64 1 k parity (residue_point k) (MLKEMLayer.roots 0)
  _ _ Hk Hd C0 (point_power_0 k Hk); first 2 done.
have C1 : coefficient_stage (nth witness trace 1) (nth witness trace 2)
  64 2 (MLKEMLayer.roots 1).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S1 b Hb j Hj.
  exact Hpair.
have E1 := stage_component (nth witness trace 1) (nth witness trace 2)
  32 2 k parity (residue_point k) (MLKEMLayer.roots 1)
  _ _ Hk Hd C1 (point_power_1 k Hk); first 2 done.
have C2 : coefficient_stage (nth witness trace 2) (nth witness trace 3)
  32 4 (MLKEMLayer.roots 3).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S2 b Hb j Hj.
  exact Hpair.
have E2 := stage_component (nth witness trace 2) (nth witness trace 3)
  16 4 k parity (residue_point k) (MLKEMLayer.roots 3)
  _ _ Hk Hd C2 (point_power_2 k Hk); first 2 done.
have C3 : coefficient_stage (nth witness trace 3) (nth witness trace 4)
  16 8 (MLKEMLayer.roots 7).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S3 b Hb j Hj.
  exact Hpair.
have E3 := stage_component (nth witness trace 3) (nth witness trace 4)
  8 8 k parity (residue_point k) (MLKEMLayer.roots 7)
  _ _ Hk Hd C3 (point_power_3 k Hk); first 2 done.
have C4 : coefficient_stage (nth witness trace 4) (nth witness trace 5)
  8 16 (MLKEMLayer.roots 15).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S4 b Hb j Hj.
  exact Hpair.
have E4 := stage_component (nth witness trace 4) (nth witness trace 5)
  4 16 k parity (residue_point k) (MLKEMLayer.roots 15)
  _ _ Hk Hd C4 (point_power_4 k Hk); first 2 done.
have C5 : coefficient_stage (nth witness trace 5) (nth witness trace 6)
  4 32 (MLKEMLayer.roots 31).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S5 b Hb j Hj.
  exact Hpair.
have E5 := stage_component (nth witness trace 5) (nth witness trace 6)
  2 32 k parity (residue_point k) (MLKEMLayer.roots 31)
  _ _ Hk Hd C5 (point_power_5 k Hk); first 2 done.
have C6 : coefficient_stage (nth witness trace 6) (nth witness trace 7)
  2 64 (MLKEMLayer.roots 63).
+ move=> b Hb j Hj.
  have [_ [_ Hpair]] := S6 b Hb j Hj.
  exact Hpair.
have E6 := stage_component (nth witness trace 6) (nth witness trace 7)
  1 64 k parity (residue_point k) (MLKEMLayer.roots 63)
  _ _ Hk Hd C6 (point_power_6 k Hk); first 2 done.
have Hdiv : k %/ 128=0 by apply divz_eqP; smt().
have Hfinal := Hnorm (2*k+parity) _; first smt().
move: E0 E1 E2 E3 E4 E5 E6 Hfinal.
rewrite Hinput Hdiv /= component_one.
smt().
qed.

lemma coefficients_give_witnesses (ap out:BArray512.t) :
  remainder_coefficients ap out => remainder_witnesses ap out.
proof.
move=> Hcoeff k Hk.
apply (quadratic_remainder_witness (observe ap) 0 128 (residue_point k) 3329
  (observe out (2*k)) (observe out (2*k+1))); first done.
+ have H := Hcoeff k 0 Hk _; first done.
  by move: H; rewrite /=.
exact (Hcoeff k 1 Hk _).
qed.

lemma full_relation_result (ap out:BArray512.t) :
  (exists trace, full_relation ap trace out) =>
  remainder_coefficients ap out /\ remainder_witnesses ap out /\
    MLKEMFinalReduce.output_bound out.
proof.
move=> [trace Htrace].
have Hcoeff := full_relation_remainders ap out trace Htrace.
split; first exact Hcoeff.
split; first exact (coefficients_give_witnesses ap out Hcoeff).
by move: Htrace; rewrite /full_relation; smt().
qed.

lemma actual_ntt_staged_total (ap:BArray512.t) :
  MLKEMFullInstances0.Layer0.input_bound ap =>
  phoare [MLKEMRefTarget.M.mlkem_ref_ntt : polynomial=ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hi.
by conseq MLKEMFullSource.actual_export_full_equiv (full_result_total ap Hi) => /#.
qed.

lemma actual_ntt_quadratic_functional (ap:BArray512.t) :
  MLKEMFullInstances0.Layer0.input_bound ap =>
  hoare [MLKEMRefTarget.M.mlkem_ref_ntt : polynomial=ap ==>
    remainder_coefficients ap res /\ remainder_witnesses ap res /\
      MLKEMFinalReduce.output_bound res].
proof.
move=> Hi.
have Hpartial : hoare [MLKEMRefTarget.M.mlkem_ref_ntt : polynomial=ap ==>
  exists trace, full_relation ap trace res].
+ by conseq (actual_ntt_staged_total ap Hi).
conseq Hpartial => //.
move=> &hr _ result Htrace.
exact (full_relation_result ap result Htrace).
qed.

lemma full_view_lossless : islossless MLKEMFullView.full.
proof. proc; call full_control_total; auto. qed.

lemma actual_ntt_lossless : islossless MLKEMRefTarget.M.mlkem_ref_ntt.
proof.
by conseq MLKEMFullSource.actual_export_full_equiv full_view_lossless => /#.
qed.

lemma actual_ntt_quadratic_total (ap:BArray512.t) :
  MLKEMFullInstances0.Layer0.input_bound ap =>
  phoare [MLKEMRefTarget.M.mlkem_ref_ntt : polynomial=ap ==>
    remainder_coefficients ap res /\ remainder_witnesses ap res /\
      MLKEMFinalReduce.output_bound res] = 1%r.
proof.
move=> Hi.
by conseq actual_ntt_lossless (actual_ntt_quadratic_functional ap Hi).
qed.
