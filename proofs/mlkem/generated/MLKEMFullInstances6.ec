(* Generated instance 6 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray512 BArray256 MLKEMRefTarget MLKEMLayer.
require import MLKEMLayerView MLKEMFullView.

clone LayerBounds as Layer6 with
  op input_limit <- 24070,
  op output_limit <- 27399.
lemma layer6_admissible : Layer6.admissible.
proof. by rewrite /Layer6.admissible /=. qed.

lemma layer6_twiddle_value_0 : W16.to_sint (twiddle 64) = 2226.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_0 : roots 63 0 = 17.
proof. by rewrite /roots /decode /= layer6_twiddle_value_0 /=. qed.
lemma layer6_root_spec_0 : roots 63 0 = root_spec 64.
proof. rewrite layer6_root_0 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_1 : W16.to_sint (twiddle 65) = 430.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_1 : roots 63 1 = 2761.
proof. by rewrite /roots /decode /= layer6_twiddle_value_1 /=. qed.
lemma layer6_root_spec_1 : roots 63 1 = root_spec 65.
proof. rewrite layer6_root_1 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_2 : W16.to_sint (twiddle 66) = 555.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_2 : roots 63 2 = 583.
proof. by rewrite /roots /decode /= layer6_twiddle_value_2 /=. qed.
lemma layer6_root_spec_2 : roots 63 2 = root_spec 66.
proof. rewrite layer6_root_2 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_3 : W16.to_sint (twiddle 67) = 843.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_3 : roots 63 3 = 2649.
proof. by rewrite /roots /decode /= layer6_twiddle_value_3 /=. qed.
lemma layer6_root_spec_3 : roots 63 3 = root_spec 67.
proof. rewrite layer6_root_3 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_4 : W16.to_sint (twiddle 68) = 2078.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_4 : roots 63 4 = 1637.
proof. by rewrite /roots /decode /= layer6_twiddle_value_4 /=. qed.
lemma layer6_root_spec_4 : roots 63 4 = root_spec 68.
proof. rewrite layer6_root_4 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_5 : W16.to_sint (twiddle 69) = 871.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_5 : roots 63 5 = 723.
proof. by rewrite /roots /decode /= layer6_twiddle_value_5 /=. qed.
lemma layer6_root_spec_5 : roots 63 5 = root_spec 69.
proof. rewrite layer6_root_5 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_6 : W16.to_sint (twiddle 70) = 1550.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_6 : roots 63 6 = 2288.
proof. by rewrite /roots /decode /= layer6_twiddle_value_6 /=. qed.
lemma layer6_root_spec_6 : roots 63 6 = root_spec 70.
proof. rewrite layer6_root_6 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_7 : W16.to_sint (twiddle 71) = 105.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_7 : roots 63 7 = 1100.
proof. by rewrite /roots /decode /= layer6_twiddle_value_7 /=. qed.
lemma layer6_root_spec_7 : roots 63 7 = root_spec 71.
proof. rewrite layer6_root_7 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_8 : W16.to_sint (twiddle 72) = 422.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_8 : roots 63 8 = 1409.
proof. by rewrite /roots /decode /= layer6_twiddle_value_8 /=. qed.
lemma layer6_root_spec_8 : roots 63 8 = root_spec 72.
proof. rewrite layer6_root_8 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_9 : W16.to_sint (twiddle 73) = 587.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_9 : roots 63 9 = 2662.
proof. by rewrite /roots /decode /= layer6_twiddle_value_9 /=. qed.
lemma layer6_root_spec_9 : roots 63 9 = root_spec 73.
proof. rewrite layer6_root_9 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_10 : W16.to_sint (twiddle 74) = 177.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_10 : roots 63 10 = 3281.
proof. by rewrite /roots /decode /= layer6_twiddle_value_10 /=. qed.
lemma layer6_root_spec_10 : roots 63 10 = root_spec 74.
proof. rewrite layer6_root_10 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_11 : W16.to_sint (twiddle 75) = 3094.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_11 : roots 63 11 = 233.
proof. by rewrite /roots /decode /= layer6_twiddle_value_11 /=. qed.
lemma layer6_root_spec_11 : roots 63 11 = root_spec 75.
proof. rewrite layer6_root_11 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_12 : W16.to_sint (twiddle 76) = 3038.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_12 : roots 63 12 = 756.
proof. by rewrite /roots /decode /= layer6_twiddle_value_12 /=. qed.
lemma layer6_root_spec_12 : roots 63 12 = root_spec 76.
proof. rewrite layer6_root_12 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_13 : W16.to_sint (twiddle 77) = 2869.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_13 : roots 63 13 = 2156.
proof. by rewrite /roots /decode /= layer6_twiddle_value_13 /=. qed.
lemma layer6_root_spec_13 : roots 63 13 = root_spec 77.
proof. rewrite layer6_root_13 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_14 : W16.to_sint (twiddle 78) = 1574.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_14 : roots 63 14 = 3015.
proof. by rewrite /roots /decode /= layer6_twiddle_value_14 /=. qed.
lemma layer6_root_spec_14 : roots 63 14 = root_spec 78.
proof. rewrite layer6_root_14 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_15 : W16.to_sint (twiddle 79) = 1653.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_15 : roots 63 15 = 3050.
proof. by rewrite /roots /decode /= layer6_twiddle_value_15 /=. qed.
lemma layer6_root_spec_15 : roots 63 15 = root_spec 79.
proof. rewrite layer6_root_15 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_16 : W16.to_sint (twiddle 80) = 3083.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_16 : roots 63 16 = 1703.
proof. by rewrite /roots /decode /= layer6_twiddle_value_16 /=. qed.
lemma layer6_root_spec_16 : roots 63 16 = root_spec 80.
proof. rewrite layer6_root_16 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_17 : W16.to_sint (twiddle 81) = 778.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_17 : roots 63 17 = 1651.
proof. by rewrite /roots /decode /= layer6_twiddle_value_17 /=. qed.
lemma layer6_root_spec_17 : roots 63 17 = root_spec 81.
proof. rewrite layer6_root_17 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_18 : W16.to_sint (twiddle 82) = 1159.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_18 : roots 63 18 = 2789.
proof. by rewrite /roots /decode /= layer6_twiddle_value_18 /=. qed.
lemma layer6_root_spec_18 : roots 63 18 = root_spec 82.
proof. rewrite layer6_root_18 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_19 : W16.to_sint (twiddle 83) = 3182.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_19 : roots 63 19 = 1789.
proof. by rewrite /roots /decode /= layer6_twiddle_value_19 /=. qed.
lemma layer6_root_spec_19 : roots 63 19 = root_spec 83.
proof. rewrite layer6_root_19 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_20 : W16.to_sint (twiddle 84) = 2552.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_20 : roots 63 20 = 1847.
proof. by rewrite /roots /decode /= layer6_twiddle_value_20 /=. qed.
lemma layer6_root_spec_20 : roots 63 20 = root_spec 84.
proof. rewrite layer6_root_20 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_21 : W16.to_sint (twiddle 85) = 1483.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_21 : roots 63 21 = 952.
proof. by rewrite /roots /decode /= layer6_twiddle_value_21 /=. qed.
lemma layer6_root_spec_21 : roots 63 21 = root_spec 85.
proof. rewrite layer6_root_21 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_22 : W16.to_sint (twiddle 86) = 2727.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_22 : roots 63 22 = 1461.
proof. by rewrite /roots /decode /= layer6_twiddle_value_22 /=. qed.
lemma layer6_root_spec_22 : roots 63 22 = root_spec 86.
proof. rewrite layer6_root_22 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_23 : W16.to_sint (twiddle 87) = 1119.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_23 : roots 63 23 = 2687.
proof. by rewrite /roots /decode /= layer6_twiddle_value_23 /=. qed.
lemma layer6_root_spec_23 : roots 63 23 = root_spec 87.
proof. rewrite layer6_root_23 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_24 : W16.to_sint (twiddle 88) = 1739.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_24 : roots 63 24 = 939.
proof. by rewrite /roots /decode /= layer6_twiddle_value_24 /=. qed.
lemma layer6_root_spec_24 : roots 63 24 = root_spec 88.
proof. rewrite layer6_root_24 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_25 : W16.to_sint (twiddle 89) = 644.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_25 : roots 63 25 = 2308.
proof. by rewrite /roots /decode /= layer6_twiddle_value_25 /=. qed.
lemma layer6_root_spec_25 : roots 63 25 = root_spec 89.
proof. rewrite layer6_root_25 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_26 : W16.to_sint (twiddle 90) = 2457.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_26 : roots 63 26 = 2437.
proof. by rewrite /roots /decode /= layer6_twiddle_value_26 /=. qed.
lemma layer6_root_spec_26 : roots 63 26 = root_spec 90.
proof. rewrite layer6_root_26 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_27 : W16.to_sint (twiddle 91) = 349.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_27 : roots 63 27 = 2388.
proof. by rewrite /roots /decode /= layer6_twiddle_value_27 /=. qed.
lemma layer6_root_spec_27 : roots 63 27 = root_spec 91.
proof. rewrite layer6_root_27 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_28 : W16.to_sint (twiddle 92) = 418.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_28 : roots 63 28 = 733.
proof. by rewrite /roots /decode /= layer6_twiddle_value_28 /=. qed.
lemma layer6_root_spec_28 : roots 63 28 = root_spec 92.
proof. rewrite layer6_root_28 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_29 : W16.to_sint (twiddle 93) = 329.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_29 : roots 63 29 = 2337.
proof. by rewrite /roots /decode /= layer6_twiddle_value_29 /=. qed.
lemma layer6_root_spec_29 : roots 63 29 = root_spec 93.
proof. rewrite layer6_root_29 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_30 : W16.to_sint (twiddle 94) = 3173.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_30 : roots 63 30 = 268.
proof. by rewrite /roots /decode /= layer6_twiddle_value_30 /=. qed.
lemma layer6_root_spec_30 : roots 63 30 = root_spec 94.
proof. rewrite layer6_root_30 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_31 : W16.to_sint (twiddle 95) = 3254.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_31 : roots 63 31 = 641.
proof. by rewrite /roots /decode /= layer6_twiddle_value_31 /=. qed.
lemma layer6_root_spec_31 : roots 63 31 = root_spec 95.
proof. rewrite layer6_root_31 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_32 : W16.to_sint (twiddle 96) = 817.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_32 : roots 63 32 = 1584.
proof. by rewrite /roots /decode /= layer6_twiddle_value_32 /=. qed.
lemma layer6_root_spec_32 : roots 63 32 = root_spec 96.
proof. rewrite layer6_root_32 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_33 : W16.to_sint (twiddle 97) = 1097.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_33 : roots 63 33 = 2298.
proof. by rewrite /roots /decode /= layer6_twiddle_value_33 /=. qed.
lemma layer6_root_spec_33 : roots 63 33 = root_spec 97.
proof. rewrite layer6_root_33 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_34 : W16.to_sint (twiddle 98) = 603.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_34 : roots 63 34 = 2037.
proof. by rewrite /roots /decode /= layer6_twiddle_value_34 /=. qed.
lemma layer6_root_spec_34 : roots 63 34 = root_spec 98.
proof. rewrite layer6_root_34 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_35 : W16.to_sint (twiddle 99) = 610.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_35 : roots 63 35 = 3220.
proof. by rewrite /roots /decode /= layer6_twiddle_value_35 /=. qed.
lemma layer6_root_spec_35 : roots 63 35 = root_spec 99.
proof. rewrite layer6_root_35 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_36 : W16.to_sint (twiddle 100) = 1322.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_36 : roots 63 36 = 375.
proof. by rewrite /roots /decode /= layer6_twiddle_value_36 /=. qed.
lemma layer6_root_spec_36 : roots 63 36 = root_spec 100.
proof. rewrite layer6_root_36 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_37 : W16.to_sint (twiddle 101) = 2044.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_37 : roots 63 37 = 2549.
proof. by rewrite /roots /decode /= layer6_twiddle_value_37 /=. qed.
lemma layer6_root_spec_37 : roots 63 37 = root_spec 101.
proof. rewrite layer6_root_37 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_38 : W16.to_sint (twiddle 102) = 1864.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_38 : roots 63 38 = 2090.
proof. by rewrite /roots /decode /= layer6_twiddle_value_38 /=. qed.
lemma layer6_root_spec_38 : roots 63 38 = root_spec 102.
proof. rewrite layer6_root_38 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_39 : W16.to_sint (twiddle 103) = 384.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_39 : roots 63 39 = 1645.
proof. by rewrite /roots /decode /= layer6_twiddle_value_39 /=. qed.
lemma layer6_root_spec_39 : roots 63 39 = root_spec 103.
proof. rewrite layer6_root_39 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_40 : W16.to_sint (twiddle 104) = 2114.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_40 : roots 63 40 = 1063.
proof. by rewrite /roots /decode /= layer6_twiddle_value_40 /=. qed.
lemma layer6_root_spec_40 : roots 63 40 = root_spec 104.
proof. rewrite layer6_root_40 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_41 : W16.to_sint (twiddle 105) = 3193.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_41 : roots 63 41 = 319.
proof. by rewrite /roots /decode /= layer6_twiddle_value_41 /=. qed.
lemma layer6_root_spec_41 : roots 63 41 = root_spec 105.
proof. rewrite layer6_root_41 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_42 : W16.to_sint (twiddle 106) = 1218.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_42 : roots 63 42 = 2773.
proof. by rewrite /roots /decode /= layer6_twiddle_value_42 /=. qed.
lemma layer6_root_spec_42 : roots 63 42 = root_spec 106.
proof. rewrite layer6_root_42 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_43 : W16.to_sint (twiddle 107) = 1994.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_43 : roots 63 43 = 757.
proof. by rewrite /roots /decode /= layer6_twiddle_value_43 /=. qed.
lemma layer6_root_spec_43 : roots 63 43 = root_spec 107.
proof. rewrite layer6_root_43 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_44 : W16.to_sint (twiddle 108) = 2455.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_44 : roots 63 44 = 2099.
proof. by rewrite /roots /decode /= layer6_twiddle_value_44 /=. qed.
lemma layer6_root_spec_44 : roots 63 44 = root_spec 108.
proof. rewrite layer6_root_44 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_45 : W16.to_sint (twiddle 109) = 220.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_45 : roots 63 45 = 561.
proof. by rewrite /roots /decode /= layer6_twiddle_value_45 /=. qed.
lemma layer6_root_spec_45 : roots 63 45 = root_spec 109.
proof. rewrite layer6_root_45 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_46 : W16.to_sint (twiddle 110) = 2142.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_46 : roots 63 46 = 2466.
proof. by rewrite /roots /decode /= layer6_twiddle_value_46 /=. qed.
lemma layer6_root_spec_46 : roots 63 46 = root_spec 110.
proof. rewrite layer6_root_46 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_47 : W16.to_sint (twiddle 111) = 1670.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_47 : roots 63 47 = 2594.
proof. by rewrite /roots /decode /= layer6_twiddle_value_47 /=. qed.
lemma layer6_root_spec_47 : roots 63 47 = root_spec 111.
proof. rewrite layer6_root_47 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_48 : W16.to_sint (twiddle 112) = 2144.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_48 : roots 63 48 = 2804.
proof. by rewrite /roots /decode /= layer6_twiddle_value_48 /=. qed.
lemma layer6_root_spec_48 : roots 63 48 = root_spec 112.
proof. rewrite layer6_root_48 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_49 : W16.to_sint (twiddle 113) = 1799.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_49 : roots 63 49 = 1092.
proof. by rewrite /roots /decode /= layer6_twiddle_value_49 /=. qed.
lemma layer6_root_spec_49 : roots 63 49 = root_spec 113.
proof. rewrite layer6_root_49 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_50 : W16.to_sint (twiddle 114) = 2051.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_50 : roots 63 50 = 403.
proof. by rewrite /roots /decode /= layer6_twiddle_value_50 /=. qed.
lemma layer6_root_spec_50 : roots 63 50 = root_spec 114.
proof. rewrite layer6_root_50 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_51 : W16.to_sint (twiddle 115) = 794.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_51 : roots 63 51 = 1026.
proof. by rewrite /roots /decode /= layer6_twiddle_value_51 /=. qed.
lemma layer6_root_spec_51 : roots 63 51 = root_spec 115.
proof. rewrite layer6_root_51 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_52 : W16.to_sint (twiddle 116) = 1819.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_52 : roots 63 52 = 1143.
proof. by rewrite /roots /decode /= layer6_twiddle_value_52 /=. qed.
lemma layer6_root_spec_52 : roots 63 52 = root_spec 116.
proof. rewrite layer6_root_52 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_53 : W16.to_sint (twiddle 117) = 2475.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_53 : roots 63 53 = 2150.
proof. by rewrite /roots /decode /= layer6_twiddle_value_53 /=. qed.
lemma layer6_root_spec_53 : roots 63 53 = root_spec 117.
proof. rewrite layer6_root_53 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_54 : W16.to_sint (twiddle 118) = 2459.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_54 : roots 63 54 = 2775.
proof. by rewrite /roots /decode /= layer6_twiddle_value_54 /=. qed.
lemma layer6_root_spec_54 : roots 63 54 = root_spec 118.
proof. rewrite layer6_root_54 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_55 : W16.to_sint (twiddle 119) = 478.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_55 : roots 63 55 = 886.
proof. by rewrite /roots /decode /= layer6_twiddle_value_55 /=. qed.
lemma layer6_root_spec_55 : roots 63 55 = root_spec 119.
proof. rewrite layer6_root_55 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_56 : W16.to_sint (twiddle 120) = 3221.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_56 : roots 63 56 = 1722.
proof. by rewrite /roots /decode /= layer6_twiddle_value_56 /=. qed.
lemma layer6_root_spec_56 : roots 63 56 = root_spec 120.
proof. rewrite layer6_root_56 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_57 : W16.to_sint (twiddle 121) = 3021.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_57 : roots 63 57 = 1212.
proof. by rewrite /roots /decode /= layer6_twiddle_value_57 /=. qed.
lemma layer6_root_spec_57 : roots 63 57 = root_spec 121.
proof. rewrite layer6_root_57 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_58 : W16.to_sint (twiddle 122) = 996.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_58 : roots 63 58 = 1874.
proof. by rewrite /roots /decode /= layer6_twiddle_value_58 /=. qed.
lemma layer6_root_spec_58 : roots 63 58 = root_spec 122.
proof. rewrite layer6_root_58 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_59 : W16.to_sint (twiddle 123) = 991.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_59 : roots 63 59 = 1029.
proof. by rewrite /roots /decode /= layer6_twiddle_value_59 /=. qed.
lemma layer6_root_spec_59 : roots 63 59 = root_spec 123.
proof. rewrite layer6_root_59 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_60 : W16.to_sint (twiddle 124) = 958.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_60 : roots 63 60 = 2110.
proof. by rewrite /roots /decode /= layer6_twiddle_value_60 /=. qed.
lemma layer6_root_spec_60 : roots 63 60 = root_spec 124.
proof. rewrite layer6_root_60 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_61 : W16.to_sint (twiddle 125) = 1869.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_61 : roots 63 61 = 2935.
proof. by rewrite /roots /decode /= layer6_twiddle_value_61 /=. qed.
lemma layer6_root_spec_61 : roots 63 61 = root_spec 125.
proof. rewrite layer6_root_61 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_62 : W16.to_sint (twiddle 126) = 1522.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_62 : roots 63 62 = 885.
proof. by rewrite /roots /decode /= layer6_twiddle_value_62 /=. qed.
lemma layer6_root_spec_62 : roots 63 62 = root_spec 126.
proof. rewrite layer6_root_62 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddle_value_63 : W16.to_sint (twiddle 127) = 1628.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer6_root_63 : roots 63 63 = 2154.
proof. by rewrite /roots /decode /= layer6_twiddle_value_63 /=. qed.
lemma layer6_root_spec_63 : roots 63 63 = root_spec 127.
proof. rewrite layer6_root_63 /root_spec /reverse7; by simplify. qed.

lemma layer6_twiddles : twiddles_valid 63 64.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer6_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer6_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer6_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer6_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer6_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer6_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer6_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer6_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer6_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer6_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer6_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer6_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer6_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer6_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer6_twiddle_value_14 /=.
case (b = 15) => E15.
+ by rewrite E15 /= layer6_twiddle_value_15 /=.
case (b = 16) => E16.
+ by rewrite E16 /= layer6_twiddle_value_16 /=.
case (b = 17) => E17.
+ by rewrite E17 /= layer6_twiddle_value_17 /=.
case (b = 18) => E18.
+ by rewrite E18 /= layer6_twiddle_value_18 /=.
case (b = 19) => E19.
+ by rewrite E19 /= layer6_twiddle_value_19 /=.
case (b = 20) => E20.
+ by rewrite E20 /= layer6_twiddle_value_20 /=.
case (b = 21) => E21.
+ by rewrite E21 /= layer6_twiddle_value_21 /=.
case (b = 22) => E22.
+ by rewrite E22 /= layer6_twiddle_value_22 /=.
case (b = 23) => E23.
+ by rewrite E23 /= layer6_twiddle_value_23 /=.
case (b = 24) => E24.
+ by rewrite E24 /= layer6_twiddle_value_24 /=.
case (b = 25) => E25.
+ by rewrite E25 /= layer6_twiddle_value_25 /=.
case (b = 26) => E26.
+ by rewrite E26 /= layer6_twiddle_value_26 /=.
case (b = 27) => E27.
+ by rewrite E27 /= layer6_twiddle_value_27 /=.
case (b = 28) => E28.
+ by rewrite E28 /= layer6_twiddle_value_28 /=.
case (b = 29) => E29.
+ by rewrite E29 /= layer6_twiddle_value_29 /=.
case (b = 30) => E30.
+ by rewrite E30 /= layer6_twiddle_value_30 /=.
case (b = 31) => E31.
+ by rewrite E31 /= layer6_twiddle_value_31 /=.
case (b = 32) => E32.
+ by rewrite E32 /= layer6_twiddle_value_32 /=.
case (b = 33) => E33.
+ by rewrite E33 /= layer6_twiddle_value_33 /=.
case (b = 34) => E34.
+ by rewrite E34 /= layer6_twiddle_value_34 /=.
case (b = 35) => E35.
+ by rewrite E35 /= layer6_twiddle_value_35 /=.
case (b = 36) => E36.
+ by rewrite E36 /= layer6_twiddle_value_36 /=.
case (b = 37) => E37.
+ by rewrite E37 /= layer6_twiddle_value_37 /=.
case (b = 38) => E38.
+ by rewrite E38 /= layer6_twiddle_value_38 /=.
case (b = 39) => E39.
+ by rewrite E39 /= layer6_twiddle_value_39 /=.
case (b = 40) => E40.
+ by rewrite E40 /= layer6_twiddle_value_40 /=.
case (b = 41) => E41.
+ by rewrite E41 /= layer6_twiddle_value_41 /=.
case (b = 42) => E42.
+ by rewrite E42 /= layer6_twiddle_value_42 /=.
case (b = 43) => E43.
+ by rewrite E43 /= layer6_twiddle_value_43 /=.
case (b = 44) => E44.
+ by rewrite E44 /= layer6_twiddle_value_44 /=.
case (b = 45) => E45.
+ by rewrite E45 /= layer6_twiddle_value_45 /=.
case (b = 46) => E46.
+ by rewrite E46 /= layer6_twiddle_value_46 /=.
case (b = 47) => E47.
+ by rewrite E47 /= layer6_twiddle_value_47 /=.
case (b = 48) => E48.
+ by rewrite E48 /= layer6_twiddle_value_48 /=.
case (b = 49) => E49.
+ by rewrite E49 /= layer6_twiddle_value_49 /=.
case (b = 50) => E50.
+ by rewrite E50 /= layer6_twiddle_value_50 /=.
case (b = 51) => E51.
+ by rewrite E51 /= layer6_twiddle_value_51 /=.
case (b = 52) => E52.
+ by rewrite E52 /= layer6_twiddle_value_52 /=.
case (b = 53) => E53.
+ by rewrite E53 /= layer6_twiddle_value_53 /=.
case (b = 54) => E54.
+ by rewrite E54 /= layer6_twiddle_value_54 /=.
case (b = 55) => E55.
+ by rewrite E55 /= layer6_twiddle_value_55 /=.
case (b = 56) => E56.
+ by rewrite E56 /= layer6_twiddle_value_56 /=.
case (b = 57) => E57.
+ by rewrite E57 /= layer6_twiddle_value_57 /=.
case (b = 58) => E58.
+ by rewrite E58 /= layer6_twiddle_value_58 /=.
case (b = 59) => E59.
+ by rewrite E59 /= layer6_twiddle_value_59 /=.
case (b = 60) => E60.
+ by rewrite E60 /= layer6_twiddle_value_60 /=.
case (b = 61) => E61.
+ by rewrite E61 /= layer6_twiddle_value_61 /=.
case (b = 62) => E62.
+ by rewrite E62 /= layer6_twiddle_value_62 /=.
have -> : b = 63 by smt().
by rewrite /= layer6_twiddle_value_63 /=.
qed.

lemma layer6_layer_functional (ap : BArray512.t) :
  Layer6.input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=2 /\ zetasctr=63 ==>
    Layer6.Shared.stage ap res.`1 2 64 (MLKEMLayer.roots 63) /\
    Layer6.output_bound res.`1 /\ res.`2=127 /\ res.`3=1].
proof.
move=> Hi.
have H := Layer6.layer_functional ap 2 64 63
  layer6_admissible _ _ _ _ layer6_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer6_layer_call (ap : BArray512.t) :
  hoare [MLKEMLayerView.layer :
    rp=ap /\ len=2 /\ zetasctr=63 /\ Layer6.input_bound ap ==>
    Layer6.Shared.stage ap res.`1 2 64 (MLKEMLayer.roots 63) /\
    Layer6.output_bound res.`1 /\ res.`2=127 /\ res.`3=1].
proof.
case (Layer6.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer6_layer_functional ap Hi) => /#.
qed.
lemma layer6_layer_total (ap : BArray512.t) :
  Layer6.input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=2 /\ zetasctr=63 ==>
    Layer6.Shared.stage ap res.`1 2 64 (MLKEMLayer.roots 63) /\
    Layer6.output_bound res.`1 /\ res.`2=127 /\ res.`3=1] = 1%r.
proof.
move=> Hi.
have H := Layer6.layer_total ap 2 64 63
  layer6_admissible _ _ _ _ layer6_twiddles Hi; first 4 done.
exact H.
qed.
