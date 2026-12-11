(* Generated scalar instance 6; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer6 with
  op input_limit <- 58671110,
  op output_limit <- 67051527.
lemma layer6_admissible : Layer6.admissible.
proof. by rewrite /Layer6.admissible /=. qed.

lemma layer6_twiddle_value_0 : W32.to_sint (twiddle 63) = -3930395.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_0 : roots (62) 0 = 3073009.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_0 /=. qed.
lemma layer6_root_spec_0 : roots (62) 0 = root_spec 64.
proof. rewrite layer6_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_1 : W32.to_sint (twiddle 64) = -1528703.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_1 : roots (62) 1 = 1277625.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_1 /=. qed.
lemma layer6_root_spec_1 : roots (62) 1 = root_spec 65.
proof. rewrite layer6_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_2 : W32.to_sint (twiddle 65) = -3677745.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_2 : roots (62) 2 = 5744944.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_2 /=. qed.
lemma layer6_root_spec_2 : roots (62) 2 = root_spec 66.
proof. rewrite layer6_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_3 : W32.to_sint (twiddle 66) = -3041255.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_3 : roots (62) 3 = 3852015.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_3 /=. qed.
lemma layer6_root_spec_3 : roots (62) 3 = root_spec 67.
proof. rewrite layer6_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_4 : W32.to_sint (twiddle 67) = -1452451.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_4 : roots (62) 4 = 4183372.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_4 /=. qed.
lemma layer6_root_spec_4 : roots (62) 4 = root_spec 68.
proof. rewrite layer6_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_5 : W32.to_sint (twiddle 68) = 3475950.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_5 : roots (62) 5 = 5157610.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_5 /=. qed.
lemma layer6_root_spec_5 : roots (62) 5 = root_spec 69.
proof. rewrite layer6_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_6 : W32.to_sint (twiddle 69) = 2176455.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_6 : roots (62) 6 = 5258977.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_6 /=. qed.
lemma layer6_root_spec_6 : roots (62) 6 = root_spec 70.
proof. rewrite layer6_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_7 : W32.to_sint (twiddle 70) = -1585221.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_7 : roots (62) 7 = 8106357.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_7 /=. qed.
lemma layer6_root_spec_7 : roots (62) 7 = root_spec 71.
proof. rewrite layer6_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_8 : W32.to_sint (twiddle 71) = -1257611.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_8 : roots (62) 8 = 2508980.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_8 /=. qed.
lemma layer6_root_spec_8 : roots (62) 8 = root_spec 72.
proof. rewrite layer6_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_9 : W32.to_sint (twiddle 72) = 1939314.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_9 : roots (62) 9 = 2028118.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_9 /=. qed.
lemma layer6_root_spec_9 : roots (62) 9 = root_spec 73.
proof. rewrite layer6_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_10 : W32.to_sint (twiddle 73) = -4083598.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_10 : roots (62) 10 = 1937570.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_10 /=. qed.
lemma layer6_root_spec_10 : roots (62) 10 = root_spec 74.
proof. rewrite layer6_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_11 : W32.to_sint (twiddle 74) = -1000202.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_11 : roots (62) 11 = 4564692.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_11 /=. qed.
lemma layer6_root_spec_11 : roots (62) 11 = root_spec 75.
proof. rewrite layer6_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_12 : W32.to_sint (twiddle 75) = -3190144.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_12 : roots (62) 12 = 2811291.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_12 /=. qed.
lemma layer6_root_spec_12 : roots (62) 12 = root_spec 76.
proof. rewrite layer6_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_13 : W32.to_sint (twiddle 76) = -3157330.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_13 : roots (62) 13 = 5396636.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_13 /=. qed.
lemma layer6_root_spec_13 : roots (62) 13 = root_spec 77.
proof. rewrite layer6_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_14 : W32.to_sint (twiddle 77) = -3632928.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_14 : roots (62) 14 = 7270901.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_14 /=. qed.
lemma layer6_root_spec_14 : roots (62) 14 = root_spec 78.
proof. rewrite layer6_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_15 : W32.to_sint (twiddle 78) = 126922.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_15 : roots (62) 15 = 4158088.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_15 /=. qed.
lemma layer6_root_spec_15 : roots (62) 15 = root_spec 79.
proof. rewrite layer6_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_16 : W32.to_sint (twiddle 79) = 3412210.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_16 : roots (62) 16 = 1528066.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_16 /=. qed.
lemma layer6_root_spec_16 : roots (62) 16 = root_spec 80.
proof. rewrite layer6_root_16 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_17 : W32.to_sint (twiddle 80) = -983419.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_17 : roots (62) 17 = 482649.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_17 /=. qed.
lemma layer6_root_spec_17 : roots (62) 17 = root_spec 81.
proof. rewrite layer6_root_17 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_18 : W32.to_sint (twiddle 81) = 2147896.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_18 : roots (62) 18 = 1148858.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_18 /=. qed.
lemma layer6_root_spec_18 : roots (62) 18 = root_spec 82.
proof. rewrite layer6_root_18 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_19 : W32.to_sint (twiddle 82) = 2715295.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_19 : roots (62) 19 = 5418153.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_19 /=. qed.
lemma layer6_root_spec_19 : roots (62) 19 = root_spec 83.
proof. rewrite layer6_root_19 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_20 : W32.to_sint (twiddle 83) = -2967645.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_20 : roots (62) 20 = 7814814.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_20 /=. qed.
lemma layer6_root_spec_20 : roots (62) 20 = root_spec 84.
proof. rewrite layer6_root_20 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_21 : W32.to_sint (twiddle 84) = -3693493.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_21 : roots (62) 21 = 169688.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_21 /=. qed.
lemma layer6_root_spec_21 : roots (62) 21 = root_spec 85.
proof. rewrite layer6_root_21 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_22 : W32.to_sint (twiddle 85) = -411027.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_22 : roots (62) 22 = 2462444.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_22 /=. qed.
lemma layer6_root_spec_22 : roots (62) 22 = root_spec 86.
proof. rewrite layer6_root_22 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_23 : W32.to_sint (twiddle 86) = -2477047.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_23 : roots (62) 23 = 5046034.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_23 /=. qed.
lemma layer6_root_spec_23 : roots (62) 23 = root_spec 87.
proof. rewrite layer6_root_23 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_24 : W32.to_sint (twiddle 87) = -671102.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_24 : roots (62) 24 = 4213992.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_24 /=. qed.
lemma layer6_root_spec_24 : roots (62) 24 = root_spec 88.
proof. rewrite layer6_root_24 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_25 : W32.to_sint (twiddle 88) = -1228525.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_25 : roots (62) 25 = 4892034.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_25 /=. qed.
lemma layer6_root_spec_25 : roots (62) 25 = root_spec 89.
proof. rewrite layer6_root_25 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_26 : W32.to_sint (twiddle 89) = -22981.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_26 : roots (62) 26 = 1987814.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_26 /=. qed.
lemma layer6_root_spec_26 : roots (62) 26 = root_spec 90.
proof. rewrite layer6_root_26 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_27 : W32.to_sint (twiddle 90) = -1308169.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_27 : roots (62) 27 = 5183169.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_27 /=. qed.
lemma layer6_root_spec_27 : roots (62) 27 = root_spec 91.
proof. rewrite layer6_root_27 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_28 : W32.to_sint (twiddle 91) = -381987.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_28 : roots (62) 28 = 1736313.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_28 /=. qed.
lemma layer6_root_spec_28 : roots (62) 28 = root_spec 92.
proof. rewrite layer6_root_28 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_29 : W32.to_sint (twiddle 92) = 1349076.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_29 : roots (62) 29 = 235407.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_29 /=. qed.
lemma layer6_root_spec_29 : roots (62) 29 = root_spec 93.
proof. rewrite layer6_root_29 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_30 : W32.to_sint (twiddle 93) = 1852771.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_30 : roots (62) 30 = 5130263.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_30 /=. qed.
lemma layer6_root_spec_30 : roots (62) 30 = root_spec 94.
proof. rewrite layer6_root_30 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_31 : W32.to_sint (twiddle 94) = -1430430.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_31 : roots (62) 31 = 3258457.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_31 /=. qed.
lemma layer6_root_spec_31 : roots (62) 31 = root_spec 95.
proof. rewrite layer6_root_31 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_32 : W32.to_sint (twiddle 95) = -3343383.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_32 : roots (62) 32 = 5801164.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_32 /=. qed.
lemma layer6_root_spec_32 : roots (62) 32 = root_spec 96.
proof. rewrite layer6_root_32 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_33 : W32.to_sint (twiddle 96) = 264944.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_33 : roots (62) 33 = 1787943.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_33 /=. qed.
lemma layer6_root_spec_33 : roots (62) 33 = root_spec 97.
proof. rewrite layer6_root_33 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_34 : W32.to_sint (twiddle 97) = 508951.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_34 : roots (62) 34 = 5989328.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_34 /=. qed.
lemma layer6_root_spec_34 : roots (62) 34 = root_spec 98.
proof. rewrite layer6_root_34 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_35 : W32.to_sint (twiddle 98) = 3097992.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_35 : roots (62) 35 = 6125690.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_35 /=. qed.
lemma layer6_root_spec_35 : roots (62) 35 = root_spec 99.
proof. rewrite layer6_root_35 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_36 : W32.to_sint (twiddle 99) = 44288.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_36 : roots (62) 36 = 3482206.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_36 /=. qed.
lemma layer6_root_spec_36 : roots (62) 36 = root_spec 100.
proof. rewrite layer6_root_36 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_37 : W32.to_sint (twiddle 100) = -1100098.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_37 : roots (62) 37 = 4197502.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_37 /=. qed.
lemma layer6_root_spec_37 : roots (62) 37 = root_spec 101.
proof. rewrite layer6_root_37 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_38 : W32.to_sint (twiddle 101) = 904516.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_38 : roots (62) 38 = 7080401.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_38 /=. qed.
lemma layer6_root_spec_38 : roots (62) 38 = root_spec 102.
proof. rewrite layer6_root_38 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_39 : W32.to_sint (twiddle 102) = 3958618.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_39 : roots (62) 39 = 6018354.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_39 /=. qed.
lemma layer6_root_spec_39 : roots (62) 39 = root_spec 103.
proof. rewrite layer6_root_39 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_40 : W32.to_sint (twiddle 103) = -3724342.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_40 : roots (62) 40 = 7062739.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_40 /=. qed.
lemma layer6_root_spec_40 : roots (62) 40 = root_spec 104.
proof. rewrite layer6_root_40 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_41 : W32.to_sint (twiddle 104) = -8578.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_41 : roots (62) 41 = 2461387.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_41 /=. qed.
lemma layer6_root_spec_41 : roots (62) 41 = root_spec 105.
proof. rewrite layer6_root_41 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_42 : W32.to_sint (twiddle 105) = 1653064.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_42 : roots (62) 42 = 3035980.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_42 /=. qed.
lemma layer6_root_spec_42 : roots (62) 42 = root_spec 106.
proof. rewrite layer6_root_42 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_43 : W32.to_sint (twiddle 106) = -3249728.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_43 : roots (62) 43 = 621164.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_43 /=. qed.
lemma layer6_root_spec_43 : roots (62) 43 = root_spec 107.
proof. rewrite layer6_root_43 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_44 : W32.to_sint (twiddle 107) = 2389356.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_44 : roots (62) 44 = 3901472.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_44 /=. qed.
lemma layer6_root_spec_44 : roots (62) 44 = root_spec 108.
proof. rewrite layer6_root_44 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_45 : W32.to_sint (twiddle 108) = -210977.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_45 : roots (62) 45 = 7153756.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_45 /=. qed.
lemma layer6_root_spec_45 : roots (62) 45 = root_spec 109.
proof. rewrite layer6_root_45 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_46 : W32.to_sint (twiddle 109) = 759969.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_46 : roots (62) 46 = 2925816.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_46 /=. qed.
lemma layer6_root_spec_46 : roots (62) 46 = root_spec 110.
proof. rewrite layer6_root_46 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_47 : W32.to_sint (twiddle 110) = -1316856.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_47 : roots (62) 47 = 3374250.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_47 /=. qed.
lemma layer6_root_spec_47 : roots (62) 47 = root_spec 111.
proof. rewrite layer6_root_47 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_48 : W32.to_sint (twiddle 111) = 189548.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_48 : roots (62) 48 = 1356448.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_48 /=. qed.
lemma layer6_root_spec_48 : roots (62) 48 = root_spec 112.
proof. rewrite layer6_root_48 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_49 : W32.to_sint (twiddle 112) = -3553272.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_49 : roots (62) 49 = 5604662.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_49 /=. qed.
lemma layer6_root_spec_49 : roots (62) 49 = root_spec 113.
proof. rewrite layer6_root_49 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_50 : W32.to_sint (twiddle 113) = 3159746.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_50 : roots (62) 50 = 2683270.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_50 /=. qed.
lemma layer6_root_spec_50 : roots (62) 50 = root_spec 114.
proof. rewrite layer6_root_50 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_51 : W32.to_sint (twiddle 114) = -1851402.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_51 : roots (62) 51 = 5601629.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_51 /=. qed.
lemma layer6_root_spec_51 : roots (62) 51 = root_spec 115.
proof. rewrite layer6_root_51 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_52 : W32.to_sint (twiddle 115) = -2409325.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_52 : roots (62) 52 = 4912752.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_52 /=. qed.
lemma layer6_root_spec_52 : roots (62) 52 = root_spec 116.
proof. rewrite layer6_root_52 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_53 : W32.to_sint (twiddle 116) = -177440.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_53 : roots (62) 53 = 2312838.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_53 /=. qed.
lemma layer6_root_spec_53 : roots (62) 53 = root_spec 117.
proof. rewrite layer6_root_53 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_54 : W32.to_sint (twiddle 117) = 1315589.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_54 : roots (62) 54 = 7727142.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_54 /=. qed.
lemma layer6_root_spec_54 : roots (62) 54 = root_spec 118.
proof. rewrite layer6_root_54 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_55 : W32.to_sint (twiddle 118) = 1341330.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_55 : roots (62) 55 = 7921254.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_55 /=. qed.
lemma layer6_root_spec_55 : roots (62) 55 = root_spec 119.
proof. rewrite layer6_root_55 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_56 : W32.to_sint (twiddle 119) = 1285669.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_56 : roots (62) 56 = 348812.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_56 /=. qed.
lemma layer6_root_spec_56 : roots (62) 56 = root_spec 120.
proof. rewrite layer6_root_56 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_57 : W32.to_sint (twiddle 120) = -1584928.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_57 : roots (62) 57 = 8052569.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_57 /=. qed.
lemma layer6_root_spec_57 : roots (62) 57 = root_spec 121.
proof. rewrite layer6_root_57 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_58 : W32.to_sint (twiddle 121) = -812732.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_58 : roots (62) 58 = 1011223.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_58 /=. qed.
lemma layer6_root_spec_58 : roots (62) 58 = root_spec 122.
proof. rewrite layer6_root_58 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_59 : W32.to_sint (twiddle 122) = -1439742.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_59 : roots (62) 59 = 6026202.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_59 /=. qed.
lemma layer6_root_spec_59 : roots (62) 59 = root_spec 123.
proof. rewrite layer6_root_59 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_60 : W32.to_sint (twiddle 123) = -3019102.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_60 : roots (62) 60 = 4561790.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_60 /=. qed.
lemma layer6_root_spec_60 : roots (62) 60 = root_spec 124.
proof. rewrite layer6_root_60 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_61 : W32.to_sint (twiddle 124) = -3881060.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_61 : roots (62) 61 = 6458164.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_61 /=. qed.
lemma layer6_root_spec_61 : roots (62) 61 = root_spec 125.
proof. rewrite layer6_root_61 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_62 : W32.to_sint (twiddle 125) = -3628969.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_62 : roots (62) 62 = 6143691.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_62 /=. qed.
lemma layer6_root_spec_62 : roots (62) 62 = root_spec 126.
proof. rewrite layer6_root_62 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_63 : W32.to_sint (twiddle 126) = 3839961.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_63 : roots (62) 63 = 1744507.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer6_twiddle_value_63 /=. qed.
lemma layer6_root_spec_63 : roots (62) 63 = root_spec 127.
proof. rewrite layer6_root_63 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddles : twiddles_valid (62) 64.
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

lemma layer6_layer_functional (ap : BArray1024.t) :
  Layer6.input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (62) /\ lAYER=1 ==>
    Layer6.Shared.stage ap res.`1 2 64 (MLDSALayer.roots (62)) /\
    Layer6.output_bound res.`1 /\ res.`2=W64.of_int 126].
proof.
move=> Hi.
have H := Layer6.layer_functional ap 1 2 64 (62)
  layer6_admissible _ _ _ _ _ _ layer6_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer6_layer_total (ap : BArray1024.t) :
  Layer6.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (62) /\ lAYER=1 ==>
    Layer6.Shared.stage ap res.`1 2 64 (MLDSALayer.roots (62)) /\
    Layer6.output_bound res.`1 /\ res.`2=W64.of_int 126] = 1%r.
proof.
move=> Hi.
have H := Layer6.layer_total ap 1 2 64 (62)
  layer6_admissible _ _ _ _ _ _ layer6_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer6_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (62) /\ lAYER=1 /\ Layer6.input_bound ap ==>
    Layer6.Shared.stage ap res.`1 2 64 (MLDSALayer.roots (62)) /\
    Layer6.output_bound res.`1 /\ res.`2=W64.of_int 126].
proof.
case (Layer6.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer6_layer_functional ap Hi) => /#.
qed.
