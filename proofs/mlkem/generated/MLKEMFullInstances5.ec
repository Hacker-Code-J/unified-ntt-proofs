(* Generated instance 5 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray512 BArray256 MLKEMRefTarget MLKEMLayer.
require import MLKEMLayerView MLKEMFullView.

clone LayerBounds as Layer5 with
  op input_limit <- 20741,
  op output_limit <- 24070.
lemma layer5_admissible : Layer5.admissible.
proof. by rewrite /Layer5.admissible /=. qed.

lemma layer5_twiddle_value_0 : W16.to_sint (twiddle 32) = 1223.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_0 : roots 31 0 = 289.
proof. by rewrite /roots /decode /= layer5_twiddle_value_0 /=. qed.
lemma layer5_root_spec_0 : roots 31 0 = root_spec 32.
proof. rewrite layer5_root_0 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_1 : W16.to_sint (twiddle 33) = 652.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_1 : roots 31 1 = 331.
proof. by rewrite /roots /decode /= layer5_twiddle_value_1 /=. qed.
lemma layer5_root_spec_1 : roots 31 1 = root_spec 33.
proof. rewrite layer5_root_1 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_2 : W16.to_sint (twiddle 34) = 2777.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_2 : roots 31 2 = 3253.
proof. by rewrite /roots /decode /= layer5_twiddle_value_2 /=. qed.
lemma layer5_root_spec_2 : roots 31 2 = root_spec 34.
proof. rewrite layer5_root_2 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_3 : W16.to_sint (twiddle 35) = 1015.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_3 : roots 31 3 = 1756.
proof. by rewrite /roots /decode /= layer5_twiddle_value_3 /=. qed.
lemma layer5_root_spec_3 : roots 31 3 = root_spec 35.
proof. rewrite layer5_root_3 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_4 : W16.to_sint (twiddle 36) = 2036.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_4 : roots 31 4 = 1197.
proof. by rewrite /roots /decode /= layer5_twiddle_value_4 /=. qed.
lemma layer5_root_spec_4 : roots 31 4 = root_spec 36.
proof. rewrite layer5_root_4 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_5 : W16.to_sint (twiddle 37) = 1491.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_5 : roots 31 5 = 2304.
proof. by rewrite /roots /decode /= layer5_twiddle_value_5 /=. qed.
lemma layer5_root_spec_5 : roots 31 5 = root_spec 37.
proof. rewrite layer5_root_5 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_6 : W16.to_sint (twiddle 38) = 3047.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_6 : roots 31 6 = 2277.
proof. by rewrite /roots /decode /= layer5_twiddle_value_6 /=. qed.
lemma layer5_root_spec_6 : roots 31 6 = root_spec 38.
proof. rewrite layer5_root_6 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_7 : W16.to_sint (twiddle 39) = 1785.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_7 : roots 31 7 = 2055.
proof. by rewrite /roots /decode /= layer5_twiddle_value_7 /=. qed.
lemma layer5_root_spec_7 : roots 31 7 = root_spec 39.
proof. rewrite layer5_root_7 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_8 : W16.to_sint (twiddle 40) = 516.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_8 : roots 31 8 = 650.
proof. by rewrite /roots /decode /= layer5_twiddle_value_8 /=. qed.
lemma layer5_root_spec_8 : roots 31 8 = root_spec 40.
proof. rewrite layer5_root_8 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_9 : W16.to_sint (twiddle 41) = 3321.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_9 : roots 31 9 = 1977.
proof. by rewrite /roots /decode /= layer5_twiddle_value_9 /=. qed.
lemma layer5_root_spec_9 : roots 31 9 = root_spec 41.
proof. rewrite layer5_root_9 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_10 : W16.to_sint (twiddle 42) = 3009.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_10 : roots 31 10 = 2513.
proof. by rewrite /roots /decode /= layer5_twiddle_value_10 /=. qed.
lemma layer5_root_spec_10 : roots 31 10 = root_spec 42.
proof. rewrite layer5_root_10 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_11 : W16.to_sint (twiddle 43) = 2663.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_11 : roots 31 11 = 632.
proof. by rewrite /roots /decode /= layer5_twiddle_value_11 /=. qed.
lemma layer5_root_spec_11 : roots 31 11 = root_spec 43.
proof. rewrite layer5_root_11 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_12 : W16.to_sint (twiddle 44) = 1711.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_12 : roots 31 12 = 2865.
proof. by rewrite /roots /decode /= layer5_twiddle_value_12 /=. qed.
lemma layer5_root_spec_12 : roots 31 12 = root_spec 44.
proof. rewrite layer5_root_12 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_13 : W16.to_sint (twiddle 45) = 2167.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_13 : roots 31 13 = 33.
proof. by rewrite /roots /decode /= layer5_twiddle_value_13 /=. qed.
lemma layer5_root_spec_13 : roots 31 13 = root_spec 45.
proof. rewrite layer5_root_13 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_14 : W16.to_sint (twiddle 46) = 126.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_14 : roots 31 14 = 1320.
proof. by rewrite /roots /decode /= layer5_twiddle_value_14 /=. qed.
lemma layer5_root_spec_14 : roots 31 14 = root_spec 46.
proof. rewrite layer5_root_14 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_15 : W16.to_sint (twiddle 47) = 1469.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_15 : roots 31 15 = 1915.
proof. by rewrite /roots /decode /= layer5_twiddle_value_15 /=. qed.
lemma layer5_root_spec_15 : roots 31 15 = root_spec 47.
proof. rewrite layer5_root_15 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_16 : W16.to_sint (twiddle 48) = 2476.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_16 : roots 31 16 = 2319.
proof. by rewrite /roots /decode /= layer5_twiddle_value_16 /=. qed.
lemma layer5_root_spec_16 : roots 31 16 = root_spec 48.
proof. rewrite layer5_root_16 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_17 : W16.to_sint (twiddle 49) = 3239.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_17 : roots 31 17 = 1435.
proof. by rewrite /roots /decode /= layer5_twiddle_value_17 /=. qed.
lemma layer5_root_spec_17 : roots 31 17 = root_spec 49.
proof. rewrite layer5_root_17 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_18 : W16.to_sint (twiddle 50) = 3058.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_18 : roots 31 18 = 807.
proof. by rewrite /roots /decode /= layer5_twiddle_value_18 /=. qed.
lemma layer5_root_spec_18 : roots 31 18 = root_spec 50.
proof. rewrite layer5_root_18 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_19 : W16.to_sint (twiddle 51) = 830.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_19 : roots 31 19 = 452.
proof. by rewrite /roots /decode /= layer5_twiddle_value_19 /=. qed.
lemma layer5_root_spec_19 : roots 31 19 = root_spec 51.
proof. rewrite layer5_root_19 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_20 : W16.to_sint (twiddle 52) = 107.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_20 : roots 31 20 = 1438.
proof. by rewrite /roots /decode /= layer5_twiddle_value_20 /=. qed.
lemma layer5_root_spec_20 : roots 31 20 = root_spec 52.
proof. rewrite layer5_root_20 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_21 : W16.to_sint (twiddle 53) = 1908.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_21 : roots 31 21 = 2868.
proof. by rewrite /roots /decode /= layer5_twiddle_value_21 /=. qed.
lemma layer5_root_spec_21 : roots 31 21 = root_spec 53.
proof. rewrite layer5_root_21 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_22 : W16.to_sint (twiddle 54) = 3082.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_22 : roots 31 22 = 1534.
proof. by rewrite /roots /decode /= layer5_twiddle_value_22 /=. qed.
lemma layer5_root_spec_22 : roots 31 22 = root_spec 54.
proof. rewrite layer5_root_22 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_23 : W16.to_sint (twiddle 55) = 2378.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_23 : roots 31 23 = 2402.
proof. by rewrite /roots /decode /= layer5_twiddle_value_23 /=. qed.
lemma layer5_root_spec_23 : roots 31 23 = root_spec 55.
proof. rewrite layer5_root_23 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_24 : W16.to_sint (twiddle 56) = 2931.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_24 : roots 31 24 = 2647.
proof. by rewrite /roots /decode /= layer5_twiddle_value_24 /=. qed.
lemma layer5_root_spec_24 : roots 31 24 = root_spec 56.
proof. rewrite layer5_root_24 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_25 : W16.to_sint (twiddle 57) = 961.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_25 : roots 31 25 = 2617.
proof. by rewrite /roots /decode /= layer5_twiddle_value_25 /=. qed.
lemma layer5_root_spec_25 : roots 31 25 = root_spec 57.
proof. rewrite layer5_root_25 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_26 : W16.to_sint (twiddle 58) = 1821.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_26 : roots 31 26 = 1481.
proof. by rewrite /roots /decode /= layer5_twiddle_value_26 /=. qed.
lemma layer5_root_spec_26 : roots 31 26 = root_spec 58.
proof. rewrite layer5_root_26 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_27 : W16.to_sint (twiddle 59) = 2604.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_27 : roots 31 27 = 648.
proof. by rewrite /roots /decode /= layer5_twiddle_value_27 /=. qed.
lemma layer5_root_spec_27 : roots 31 27 = root_spec 59.
proof. rewrite layer5_root_27 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_28 : W16.to_sint (twiddle 60) = 448.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_28 : roots 31 28 = 2474.
proof. by rewrite /roots /decode /= layer5_twiddle_value_28 /=. qed.
lemma layer5_root_spec_28 : roots 31 28 = root_spec 60.
proof. rewrite layer5_root_28 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_29 : W16.to_sint (twiddle 61) = 2264.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_29 : roots 31 29 = 3110.
proof. by rewrite /roots /decode /= layer5_twiddle_value_29 /=. qed.
lemma layer5_root_spec_29 : roots 31 29 = root_spec 61.
proof. rewrite layer5_root_29 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_30 : W16.to_sint (twiddle 62) = 677.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_30 : roots 31 30 = 1227.
proof. by rewrite /roots /decode /= layer5_twiddle_value_30 /=. qed.
lemma layer5_root_spec_30 : roots 31 30 = root_spec 62.
proof. rewrite layer5_root_30 /root_spec /reverse7; by simplify. qed.

lemma layer5_twiddle_value_31 : W16.to_sint (twiddle 63) = 2054.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer5_root_31 : roots 31 31 = 910.
proof. by rewrite /roots /decode /= layer5_twiddle_value_31 /=. qed.
lemma layer5_root_spec_31 : roots 31 31 = root_spec 63.
proof. rewrite layer5_root_31 /root_spec /reverse7; by simplify. qed.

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

lemma layer5_layer_functional (ap : BArray512.t) :
  Layer5.input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=4 /\ zetasctr=31 ==>
    Layer5.Shared.stage ap res.`1 4 32 (MLKEMLayer.roots 31) /\
    Layer5.output_bound res.`1 /\ res.`2=63 /\ res.`3=2].
proof.
move=> Hi.
have H := Layer5.layer_functional ap 4 32 31
  layer5_admissible _ _ _ _ layer5_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer5_layer_call (ap : BArray512.t) :
  hoare [MLKEMLayerView.layer :
    rp=ap /\ len=4 /\ zetasctr=31 /\ Layer5.input_bound ap ==>
    Layer5.Shared.stage ap res.`1 4 32 (MLKEMLayer.roots 31) /\
    Layer5.output_bound res.`1 /\ res.`2=63 /\ res.`3=2].
proof.
case (Layer5.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer5_layer_functional ap Hi) => /#.
qed.
lemma layer5_layer_total (ap : BArray512.t) :
  Layer5.input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=4 /\ zetasctr=31 ==>
    Layer5.Shared.stage ap res.`1 4 32 (MLKEMLayer.roots 31) /\
    Layer5.output_bound res.`1 /\ res.`2=63 /\ res.`3=2] = 1%r.
proof.
move=> Hi.
have H := Layer5.layer_total ap 4 32 31
  layer5_admissible _ _ _ _ layer5_twiddles Hi; first 4 done.
exact H.
qed.
