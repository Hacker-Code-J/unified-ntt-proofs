(* Generated instance 5 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget HAETAELayer HAETAELayerView HAETAEFullView.

clone LayerBounds as Layer5 with
  op input_limit <- 2097152,
  op output_limit <- 4194304.
lemma layer5_admissible : Layer5.admissible.
proof. by rewrite /Layer5.admissible /=. qed.

lemma layer5_twiddle_value_0 : W32.to_sint (twiddle 32) = -22562.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_0 : roots 31 0 = 39154.
proof. by rewrite /roots /decode /= layer5_twiddle_value_0 /=. qed.
lemma layer5_root_spec_0 : roots 31 0 = root_spec 32.
proof. rewrite layer5_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_1 : W32.to_sint (twiddle 33) = -6789.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_1 : roots 31 1 = 41885.
proof. by rewrite /roots /decode /= layer5_twiddle_value_1 /=. qed.
lemma layer5_root_spec_1 : roots 31 1 = root_spec 33.
proof. rewrite layer5_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_2 : W32.to_sint (twiddle 34) = -10049.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_2 : roots 31 2 = 33623.
proof. by rewrite /roots /decode /= layer5_twiddle_value_2 /=. qed.
lemma layer5_root_spec_2 : roots 31 2 = root_spec 34.
proof. rewrite layer5_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_3 : W32.to_sint (twiddle 35) = 9383.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_3 : roots 31 3 = 20574.
proof. by rewrite /roots /decode /= layer5_twiddle_value_3 /=. qed.
lemma layer5_root_spec_3 : roots 31 3 = root_spec 35.
proof. rewrite layer5_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_4 : W32.to_sint (twiddle 36) = 16304.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_4 : roots 31 4 = 49315.
proof. by rewrite /roots /decode /= layer5_twiddle_value_4 /=. qed.
lemma layer5_root_spec_4 : roots 31 4 = root_spec 36.
proof. rewrite layer5_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_5 : W32.to_sint (twiddle 37) = -12296.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_5 : roots 31 5 = 36596.
proof. by rewrite /roots /decode /= layer5_twiddle_value_5 /=. qed.
lemma layer5_root_spec_5 : roots 31 5 = root_spec 37.
proof. rewrite layer5_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_6 : W32.to_sint (twiddle 38) = 16446.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_6 : roots 31 6 = 43184.
proof. by rewrite /roots /decode /= layer5_twiddle_value_6 /=. qed.
lemma layer5_root_spec_6 : roots 31 6 = root_spec 38.
proof. rewrite layer5_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_7 : W32.to_sint (twiddle 39) = 18239.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_7 : roots 31 7 = 2569.
proof. by rewrite /roots /decode /= layer5_twiddle_value_7 /=. qed.
lemma layer5_root_spec_7 : roots 31 7 = root_spec 39.
proof. rewrite layer5_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_8 : W32.to_sint (twiddle 40) = -1296.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_8 : roots 31 8 = 51413.
proof. by rewrite /roots /decode /= layer5_twiddle_value_8 /=. qed.
lemma layer5_root_spec_8 : roots 31 8 = root_spec 40.
proof. rewrite layer5_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_9 : W32.to_sint (twiddle 41) = -19725.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_9 : roots 31 9 = 23428.
proof. by rewrite /roots /decode /= layer5_twiddle_value_9 /=. qed.
lemma layer5_root_spec_9 : roots 31 9 = root_spec 41.
proof. rewrite layer5_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_10 : W32.to_sint (twiddle 42) = -32076.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_10 : roots 31 10 = 62853.
proof. by rewrite /roots /decode /= layer5_twiddle_value_10 /=. qed.
lemma layer5_root_spec_10 : roots 31 10 = root_spec 42.
proof. rewrite layer5_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_11 : W32.to_sint (twiddle 43) = 11782.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_11 : roots 31 11 = 63739.
proof. by rewrite /roots /decode /= layer5_twiddle_value_11 /=. qed.
lemma layer5_root_spec_11 : roots 31 11 = root_spec 43.
proof. rewrite layer5_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_12 : W32.to_sint (twiddle 44) = -17941.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_12 : roots 31 12 = 45443.
proof. by rewrite /roots /decode /= layer5_twiddle_value_12 /=. qed.
lemma layer5_root_spec_12 : roots 31 12 = root_spec 44.
proof. rewrite layer5_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_13 : W32.to_sint (twiddle 45) = 29643.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_13 : roots 31 13 = 51735.
proof. by rewrite /roots /decode /= layer5_twiddle_value_13 /=. qed.
lemma layer5_root_spec_13 : roots 31 13 = root_spec 45.
proof. rewrite layer5_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_14 : W32.to_sint (twiddle 46) = -8577.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_14 : roots 31 14 = 11865.
proof. by rewrite /roots /decode /= layer5_twiddle_value_14 /=. qed.
lemma layer5_root_spec_14 : roots 31 14 = root_spec 46.
proof. rewrite layer5_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_15 : W32.to_sint (twiddle 47) = 7893.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_15 : roots 31 15 = 38566.
proof. by rewrite /roots /decode /= layer5_twiddle_value_15 /=. qed.
lemma layer5_root_spec_15 : roots 31 15 = root_spec 47.
proof. rewrite layer5_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_16 : W32.to_sint (twiddle 48) = -21464.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_16 : roots 31 16 = 10828.
proof. by rewrite /roots /decode /= layer5_twiddle_value_16 /=. qed.
lemma layer5_root_spec_16 : roots 31 16 = root_spec 48.
proof. rewrite layer5_root_16 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_17 : W32.to_sint (twiddle 49) = -19646.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_17 : roots 31 17 = 4116.
proof. by rewrite /roots /decode /= layer5_twiddle_value_17 /=. qed.
lemma layer5_root_spec_17 : roots 31 17 = root_spec 49.
proof. rewrite layer5_root_17 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_18 : W32.to_sint (twiddle 50) = -15130.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_18 : roots 31 18 = 9941.
proof. by rewrite /roots /decode /= layer5_twiddle_value_18 /=. qed.
lemma layer5_root_spec_18 : roots 31 18 = root_spec 50.
proof. rewrite layer5_root_18 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_19 : W32.to_sint (twiddle 51) = -2391.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_19 : roots 31 19 = 37358.
proof. by rewrite /roots /decode /= layer5_twiddle_value_19 /=. qed.
lemma layer5_root_spec_19 : roots 31 19 = root_spec 51.
proof. rewrite layer5_root_19 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_20 : W32.to_sint (twiddle 52) = 30608.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_20 : roots 31 20 = 31423.
proof. by rewrite /roots /decode /= layer5_twiddle_value_20 /=. qed.
lemma layer5_root_spec_20 : roots 31 20 = root_spec 52.
proof. rewrite layer5_root_20 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_21 : W32.to_sint (twiddle 53) = -23970.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_21 : roots 31 21 = 59966.
proof. by rewrite /roots /decode /= layer5_twiddle_value_21 /=. qed.
lemma layer5_root_spec_21 : roots 31 21 = root_spec 53.
proof. rewrite layer5_root_21 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_22 : W32.to_sint (twiddle 54) = -16608.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_22 : roots 31 22 = 51948.
proof. by rewrite /roots /decode /= layer5_twiddle_value_22 /=. qed.
lemma layer5_root_spec_22 : roots 31 22 = root_spec 54.
proof. rewrite layer5_root_22 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_23 : W32.to_sint (twiddle 55) = 19616.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_23 : roots 31 23 = 32616.
proof. by rewrite /roots /decode /= layer5_twiddle_value_23 /=. qed.
lemma layer5_root_spec_23 : roots 31 23 = root_spec 55.
proof. rewrite layer5_root_23 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_24 : W32.to_sint (twiddle 56) = -7941.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_24 : roots 31 24 = 58913.
proof. by rewrite /roots /decode /= layer5_twiddle_value_24 /=. qed.
lemma layer5_root_spec_24 : roots 31 24 = root_spec 56.
proof. rewrite layer5_root_24 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_25 : W32.to_sint (twiddle 57) = 26533.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_25 : roots 31 25 = 53352.
proof. by rewrite /roots /decode /= layer5_twiddle_value_25 /=. qed.
lemma layer5_root_spec_25 : roots 31 25 = root_spec 57.
proof. rewrite layer5_root_25 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_26 : W32.to_sint (twiddle 58) = -19129.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_26 : roots 31 26 = 54939.
proof. by rewrite /roots /decode /= layer5_twiddle_value_26 /=. qed.
lemma layer5_root_spec_26 : roots 31 26 = root_spec 58.
proof. rewrite layer5_root_26 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_27 : W32.to_sint (twiddle 59) = 27690.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_27 : roots 31 27 = 30202.
proof. by rewrite /roots /decode /= layer5_twiddle_value_27 /=. qed.
lemma layer5_root_spec_27 : roots 31 27 = root_spec 59.
proof. rewrite layer5_root_27 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_28 : W32.to_sint (twiddle 60) = 7597.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_28 : roots 31 28 = 26813.
proof. by rewrite /roots /decode /= layer5_twiddle_value_28 /=. qed.
lemma layer5_root_spec_28 : roots 31 28 = root_spec 60.
proof. rewrite layer5_root_28 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_29 : W32.to_sint (twiddle 61) = -11459.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_29 : roots 31 29 = 18176.
proof. by rewrite /roots /decode /= layer5_twiddle_value_29 /=. qed.
lemma layer5_root_spec_29 : roots 31 29 = root_spec 61.
proof. rewrite layer5_root_29 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_30 : W32.to_sint (twiddle 62) = 10615.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_30 : roots 31 30 = 34620.
proof. by rewrite /roots /decode /= layer5_twiddle_value_30 /=. qed.
lemma layer5_root_spec_30 : roots 31 30 = root_spec 62.
proof. rewrite layer5_root_30 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_31 : W32.to_sint (twiddle 63) = -9430.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_31 : roots 31 31 = 62778.
proof. by rewrite /roots /decode /= layer5_twiddle_value_31 /=. qed.
lemma layer5_root_spec_31 : roots 31 31 = root_spec 63.
proof. rewrite layer5_root_31 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddles : twiddles_valid 31 32.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer5_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer5_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer5_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer5_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer5_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer5_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer5_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer5_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer5_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer5_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer5_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer5_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer5_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer5_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer5_twiddle_value_14 /=.
case (b = 15) => E15.
+ by rewrite E15 /= layer5_twiddle_value_15 /=.
case (b = 16) => E16.
+ by rewrite E16 /= layer5_twiddle_value_16 /=.
case (b = 17) => E17.
+ by rewrite E17 /= layer5_twiddle_value_17 /=.
case (b = 18) => E18.
+ by rewrite E18 /= layer5_twiddle_value_18 /=.
case (b = 19) => E19.
+ by rewrite E19 /= layer5_twiddle_value_19 /=.
case (b = 20) => E20.
+ by rewrite E20 /= layer5_twiddle_value_20 /=.
case (b = 21) => E21.
+ by rewrite E21 /= layer5_twiddle_value_21 /=.
case (b = 22) => E22.
+ by rewrite E22 /= layer5_twiddle_value_22 /=.
case (b = 23) => E23.
+ by rewrite E23 /= layer5_twiddle_value_23 /=.
case (b = 24) => E24.
+ by rewrite E24 /= layer5_twiddle_value_24 /=.
case (b = 25) => E25.
+ by rewrite E25 /= layer5_twiddle_value_25 /=.
case (b = 26) => E26.
+ by rewrite E26 /= layer5_twiddle_value_26 /=.
case (b = 27) => E27.
+ by rewrite E27 /= layer5_twiddle_value_27 /=.
case (b = 28) => E28.
+ by rewrite E28 /= layer5_twiddle_value_28 /=.
case (b = 29) => E29.
+ by rewrite E29 /= layer5_twiddle_value_29 /=.
case (b = 30) => E30.
+ by rewrite E30 /= layer5_twiddle_value_30 /=.
have -> : b = 31 by smt().
by rewrite /= layer5_twiddle_value_31 /=.
qed.

lemma layer5_layer_functional (ap : BArray1024.t) :
  Layer5.input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=4 /\ zetasctr=31 ==>
    Layer5.Shared.stage ap res.`1 4 32 (HAETAELayer.roots 31) /\
    Layer5.output_bound res.`1 /\ res.`2=63 /\ res.`3=2].
proof.
move=> Hi.
have H := Layer5.layer_functional ap 4 32 31
  layer5_admissible _ _ _ _ layer5_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer5_layer_call (ap : BArray1024.t) :
  hoare [HAETAELayerView.layer :
    rp=ap /\ len=4 /\ zetasctr=31 /\ Layer5.input_bound ap ==>
    Layer5.Shared.stage ap res.`1 4 32 (HAETAELayer.roots 31) /\
    Layer5.output_bound res.`1 /\ res.`2=63 /\ res.`3=2].
proof.
case (Layer5.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer5_layer_functional ap Hi) => /#.
qed.
lemma layer5_layer_total (ap : BArray1024.t) :
  Layer5.input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=4 /\ zetasctr=31 ==>
    Layer5.Shared.stage ap res.`1 4 32 (HAETAELayer.roots 31) /\
    Layer5.output_bound res.`1 /\ res.`2=63 /\ res.`3=2] = 1%r.
proof.
move=> Hi.
have H := Layer5.layer_total ap 4 32 31
  layer5_admissible _ _ _ _ layer5_twiddles Hi; first 4 done.
exact H.
qed.
