(* Generated scalar instance 5; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer5 with
  op input_limit <- 50290693,
  op output_limit <- 58671110.
lemma layer5_admissible : Layer5.admissible.
proof. by rewrite /Layer5.admissible /=. qed.

lemma layer5_twiddle_value_0 : W32.to_sint (twiddle 31) = 2706023.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_0 : roots (30) 0 = 3602218.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_0 /=. qed.
lemma layer5_root_spec_0 : roots (30) 0 = root_spec 32.
proof. rewrite layer5_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_1 : W32.to_sint (twiddle 32) = 95776.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_1 : roots (30) 1 = 3182878.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_1 /=. qed.
lemma layer5_root_spec_1 : roots (30) 1 = root_spec 33.
proof. rewrite layer5_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_2 : W32.to_sint (twiddle 33) = 3077325.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_2 : roots (30) 2 = 2740543.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_2 /=. qed.
lemma layer5_root_spec_2 : roots (30) 2 = root_spec 34.
proof. rewrite layer5_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_3 : W32.to_sint (twiddle 34) = 3530437.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_3 : roots (30) 3 = 4793971.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_3 /=. qed.
lemma layer5_root_spec_3 : roots (30) 3 = root_spec 35.
proof. rewrite layer5_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_4 : W32.to_sint (twiddle 35) = -1661693.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_4 : roots (30) 4 = 5269599.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_4 /=. qed.
lemma layer5_root_spec_4 : roots (30) 4 = root_spec 36.
proof. rewrite layer5_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_5 : W32.to_sint (twiddle 36) = -3592148.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_5 : roots (30) 5 = 2101410.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_5 /=. qed.
lemma layer5_root_spec_5 : roots (30) 5 = root_spec 37.
proof. rewrite layer5_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_6 : W32.to_sint (twiddle 37) = -2537516.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_6 : roots (30) 6 = 3704823.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_6 /=. qed.
lemma layer5_root_spec_6 : roots (30) 6 = root_spec 38.
proof. rewrite layer5_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_7 : W32.to_sint (twiddle 38) = 3915439.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_7 : roots (30) 7 = 1159875.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_7 /=. qed.
lemma layer5_root_spec_7 : roots (30) 7 = root_spec 39.
proof. rewrite layer5_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_8 : W32.to_sint (twiddle 39) = -3861115.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_8 : roots (30) 8 = 394148.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_8 /=. qed.
lemma layer5_root_spec_8 : roots (30) 8 = root_spec 40.
proof. rewrite layer5_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_9 : W32.to_sint (twiddle 40) = -3043716.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_9 : roots (30) 9 = 928749.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_9 /=. qed.
lemma layer5_root_spec_9 : roots (30) 9 = root_spec 41.
proof. rewrite layer5_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_10 : W32.to_sint (twiddle 41) = 3574422.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_10 : roots (30) 10 = 1095468.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_10 /=. qed.
lemma layer5_root_spec_10 : roots (30) 10 = root_spec 42.
proof. rewrite layer5_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_11 : W32.to_sint (twiddle 42) = -2867647.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_11 : roots (30) 11 = 4874037.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_11 /=. qed.
lemma layer5_root_spec_11 : roots (30) 11 = root_spec 43.
proof. rewrite layer5_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_12 : W32.to_sint (twiddle 43) = 3539968.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_12 : roots (30) 12 = 2071829.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_12 /=. qed.
lemma layer5_root_spec_12 : roots (30) 12 = root_spec 44.
proof. rewrite layer5_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_13 : W32.to_sint (twiddle 44) = -300467.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_13 : roots (30) 13 = 4361428.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_13 /=. qed.
lemma layer5_root_spec_13 : roots (30) 13 = root_spec 45.
proof. rewrite layer5_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_14 : W32.to_sint (twiddle 45) = 2348700.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_14 : roots (30) 14 = 3241972.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_14 /=. qed.
lemma layer5_root_spec_14 : roots (30) 14 = root_spec 46.
proof. rewrite layer5_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_15 : W32.to_sint (twiddle 46) = -539299.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_15 : roots (30) 15 = 2156050.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_15 /=. qed.
lemma layer5_root_spec_15 : roots (30) 15 = root_spec 47.
proof. rewrite layer5_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_16 : W32.to_sint (twiddle 47) = -1699267.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_16 : roots (30) 16 = 3415069.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_16 /=. qed.
lemma layer5_root_spec_16 : roots (30) 16 = root_spec 48.
proof. rewrite layer5_root_16 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_17 : W32.to_sint (twiddle 48) = -1643818.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_17 : roots (30) 17 = 1759347.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_17 /=. qed.
lemma layer5_root_spec_17 : roots (30) 17 = root_spec 49.
proof. rewrite layer5_root_17 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_18 : W32.to_sint (twiddle 49) = 3505694.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_18 : roots (30) 18 = 7562881.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_18 /=. qed.
lemma layer5_root_spec_18 : roots (30) 18 = root_spec 50.
proof. rewrite layer5_root_18 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_19 : W32.to_sint (twiddle 50) = -3821735.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_19 : roots (30) 19 = 4805951.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_19 /=. qed.
lemma layer5_root_spec_19 : roots (30) 19 = root_spec 51.
proof. rewrite layer5_root_19 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_20 : W32.to_sint (twiddle 51) = 3507263.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_20 : roots (30) 20 = 3756790.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_20 /=. qed.
lemma layer5_root_spec_20 : roots (30) 20 = root_spec 52.
proof. rewrite layer5_root_20 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_21 : W32.to_sint (twiddle 52) = -2140649.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_21 : roots (30) 21 = 6444618.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_21 /=. qed.
lemma layer5_root_spec_21 : roots (30) 21 = root_spec 53.
proof. rewrite layer5_root_21 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_22 : W32.to_sint (twiddle 53) = -1600420.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_22 : roots (30) 22 = 6663429.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_22 /=. qed.
lemma layer5_root_spec_22 : roots (30) 22 = root_spec 54.
proof. rewrite layer5_root_22 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_23 : W32.to_sint (twiddle 54) = 3699596.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_23 : roots (30) 23 = 4430364.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_23 /=. qed.
lemma layer5_root_spec_23 : roots (30) 23 = root_spec 55.
proof. rewrite layer5_root_23 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_24 : W32.to_sint (twiddle 55) = 811944.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_24 : roots (30) 24 = 5483103.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_24 /=. qed.
lemma layer5_root_spec_24 : roots (30) 24 = root_spec 56.
proof. rewrite layer5_root_24 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_25 : W32.to_sint (twiddle 56) = 531354.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_25 : roots (30) 25 = 3192354.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_25 /=. qed.
lemma layer5_root_spec_25 : roots (30) 25 = root_spec 57.
proof. rewrite layer5_root_25 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_26 : W32.to_sint (twiddle 57) = 954230.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_26 : roots (30) 26 = 556856.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_26 /=. qed.
lemma layer5_root_spec_26 : roots (30) 26 = root_spec 58.
proof. rewrite layer5_root_26 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_27 : W32.to_sint (twiddle 58) = 3881043.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_27 : roots (30) 27 = 3870317.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_27 /=. qed.
lemma layer5_root_spec_27 : roots (30) 27 = root_spec 59.
proof. rewrite layer5_root_27 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_28 : W32.to_sint (twiddle 59) = 3900724.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_28 : roots (30) 28 = 2917338.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_28 /=. qed.
lemma layer5_root_spec_28 : roots (30) 28 = root_spec 60.
proof. rewrite layer5_root_28 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_29 : W32.to_sint (twiddle 60) = -2556880.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_29 : roots (30) 29 = 1853806.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_29 /=. qed.
lemma layer5_root_spec_29 : roots (30) 29 = root_spec 61.
proof. rewrite layer5_root_29 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_30 : W32.to_sint (twiddle 61) = 2071892.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_30 : roots (30) 30 = 3345963.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_30 /=. qed.
lemma layer5_root_spec_30 : roots (30) 30 = root_spec 62.
proof. rewrite layer5_root_30 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddle_value_31 : W32.to_sint (twiddle 62) = -2797779.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_root_31 : roots (30) 31 = 1858416.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer5_twiddle_value_31 /=. qed.
lemma layer5_root_spec_31 : roots (30) 31 = root_spec 63.
proof. rewrite layer5_root_31 /root_spec /reverse8; by simplify. qed.

lemma layer5_twiddles : twiddles_valid (30) 32.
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
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (30) /\ lAYER=2 ==>
    Layer5.Shared.stage ap res.`1 4 32 (MLDSALayer.roots (30)) /\
    Layer5.output_bound res.`1 /\ res.`2=W64.of_int 62].
proof.
move=> Hi.
have H := Layer5.layer_functional ap 2 4 32 (30)
  layer5_admissible _ _ _ _ _ _ layer5_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer5_layer_total (ap : BArray1024.t) :
  Layer5.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (30) /\ lAYER=2 ==>
    Layer5.Shared.stage ap res.`1 4 32 (MLDSALayer.roots (30)) /\
    Layer5.output_bound res.`1 /\ res.`2=W64.of_int 62] = 1%r.
proof.
move=> Hi.
have H := Layer5.layer_total ap 2 4 32 (30)
  layer5_admissible _ _ _ _ _ _ layer5_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer5_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (30) /\ lAYER=2 /\ Layer5.input_bound ap ==>
    Layer5.Shared.stage ap res.`1 4 32 (MLDSALayer.roots (30)) /\
    Layer5.output_bound res.`1 /\ res.`2=W64.of_int 62].
proof.
case (Layer5.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer5_layer_functional ap Hi) => /#.
qed.
