(* Generated instance 6 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget HAETAELayer HAETAELayerView HAETAEFullView.

clone LayerBounds as Layer6 with
  op input_limit <- 4194304,
  op output_limit <- 8388608.
lemma layer6_admissible : Layer6.admissible.
proof. by rewrite /Layer6.admissible /=. qed.

lemma layer6_twiddle_value_0 : W32.to_sint (twiddle 64) = 11591.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_0 : roots 63 0 = 52450.
proof. by rewrite /roots /decode /= layer6_twiddle_value_0 /=. qed.
lemma layer6_root_spec_0 : roots 63 0 = root_spec 64.
proof. rewrite layer6_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_1 : W32.to_sint (twiddle 65) = 7814.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_1 : roots 63 1 = 57878.
proof. by rewrite /roots /decode /= layer6_twiddle_value_1 /=. qed.
lemma layer6_root_spec_1 : roots 63 1 = root_spec 65.
proof. rewrite layer6_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_2 : W32.to_sint (twiddle 66) = 12697.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_2 : roots 63 2 = 40134.
proof. by rewrite /roots /decode /= layer6_twiddle_value_2 /=. qed.
lemma layer6_root_spec_2 : roots 63 2 = root_spec 66.
proof. rewrite layer6_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_3 : W32.to_sint (twiddle 67) = 32114.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_3 : roots 63 3 = 45451.
proof. by rewrite /roots /decode /= layer6_twiddle_value_3 /=. qed.
lemma layer6_root_spec_3 : roots 63 3 = root_spec 67.
proof. rewrite layer6_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_4 : W32.to_sint (twiddle 68) = -3761.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_4 : roots 63 4 = 37448.
proof. by rewrite /roots /decode /= layer6_twiddle_value_4 /=. qed.
lemma layer6_root_spec_4 : roots 63 4 = root_spec 68.
proof. rewrite layer6_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_5 : W32.to_sint (twiddle 69) = -9604.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_5 : roots 63 5 = 4869.
proof. by rewrite /roots /decode /= layer6_twiddle_value_5 /=. qed.
lemma layer6_root_spec_5 : roots 63 5 = root_spec 69.
proof. rewrite layer6_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_6 : W32.to_sint (twiddle 70) = 19813.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_6 : roots 63 6 = 23656.
proof. by rewrite /roots /decode /= layer6_twiddle_value_6 /=. qed.
lemma layer6_root_spec_6 : roots 63 6 = root_spec 70.
proof. rewrite layer6_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_7 : W32.to_sint (twiddle 71) = 20353.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_7 : roots 63 7 = 7610.
proof. by rewrite /roots /decode /= layer6_twiddle_value_7 /=. qed.
lemma layer6_root_spec_7 : roots 63 7 = root_spec 71.
proof. rewrite layer6_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_8 : W32.to_sint (twiddle 72) = 17456.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_8 : roots 63 8 = 32287.
proof. by rewrite /roots /decode /= layer6_twiddle_value_8 /=. qed.
lemma layer6_root_spec_8 : roots 63 8 = root_spec 72.
proof. rewrite layer6_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_9 : W32.to_sint (twiddle 73) = -16267.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_9 : roots 63 9 = 8603.
proof. by rewrite /roots /decode /= layer6_twiddle_value_9 /=. qed.
lemma layer6_root_spec_9 : roots 63 9 = root_spec 73.
proof. rewrite layer6_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_10 : W32.to_sint (twiddle 74) = -19555.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_10 : roots 63 10 = 8819.
proof. by rewrite /roots /decode /= layer6_twiddle_value_10 /=. qed.
lemma layer6_root_spec_10 : roots 63 10 = root_spec 74.
proof. rewrite layer6_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_11 : W32.to_sint (twiddle 75) = 598.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_11 : roots 63 11 = 3257.
proof. by rewrite /roots /decode /= layer6_twiddle_value_11 /=. qed.
lemma layer6_root_spec_11 : roots 63 11 = root_spec 75.
proof. rewrite layer6_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_12 : W32.to_sint (twiddle 76) = -29942.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_12 : roots 63 12 = 43406.
proof. by rewrite /roots /decode /= layer6_twiddle_value_12 /=. qed.
lemma layer6_root_spec_12 : roots 63 12 = root_spec 76.
proof. rewrite layer6_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_13 : W32.to_sint (twiddle 77) = 4538.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_13 : roots 63 13 = 17596.
proof. by rewrite /roots /decode /= layer6_twiddle_value_13 /=. qed.
lemma layer6_root_spec_13 : roots 63 13 = root_spec 77.
proof. rewrite layer6_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_14 : W32.to_sint (twiddle 78) = 835.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_14 : roots 63 14 = 9834.
proof. by rewrite /roots /decode /= layer6_twiddle_value_14 /=. qed.
lemma layer6_root_spec_14 : roots 63 14 = root_spec 78.
proof. rewrite layer6_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_15 : W32.to_sint (twiddle 79) = 15546.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_15 : roots 63 15 = 48423.
proof. by rewrite /roots /decode /= layer6_twiddle_value_15 /=. qed.
lemma layer6_root_spec_15 : roots 63 15 = root_spec 79.
proof. rewrite layer6_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_16 : W32.to_sint (twiddle 80) = 3970.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_16 : roots 63 16 = 42120.
proof. by rewrite /roots /decode /= layer6_twiddle_value_16 /=. qed.
lemma layer6_root_spec_16 : roots 63 16 = root_spec 80.
proof. rewrite layer6_root_16 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_17 : W32.to_sint (twiddle 81) = -27685.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_17 : roots 63 17 = 28189.
proof. by rewrite /roots /decode /= layer6_twiddle_value_17 /=. qed.
lemma layer6_root_spec_17 : roots 63 17 = root_spec 81.
proof. rewrite layer6_root_17 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_18 : W32.to_sint (twiddle 82) = 1488.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_18 : roots 63 18 = 10262.
proof. by rewrite /roots /decode /= layer6_twiddle_value_18 /=. qed.
lemma layer6_root_spec_18 : roots 63 18 = root_spec 82.
proof. rewrite layer6_root_18 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_19 : W32.to_sint (twiddle 83) = 8311.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_19 : roots 63 19 = 4163.
proof. by rewrite /roots /decode /= layer6_twiddle_value_19 /=. qed.
lemma layer6_root_spec_19 : roots 63 19 = root_spec 83.
proof. rewrite layer6_root_19 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_20 : W32.to_sint (twiddle 84) = -12442.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_20 : roots 63 20 = 34722.
proof. by rewrite /roots /decode /= layer6_twiddle_value_20 /=. qed.
lemma layer6_root_spec_20 : roots 63 20 = root_spec 84.
proof. rewrite layer6_root_20 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_21 : W32.to_sint (twiddle 85) = 31352.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_21 : roots 63 21 = 36554.
proof. by rewrite /roots /decode /= layer6_twiddle_value_21 /=. qed.
lemma layer6_root_spec_21 : roots 63 21 = root_spec 85.
proof. rewrite layer6_root_21 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_22 : W32.to_sint (twiddle 86) = -17631.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_22 : roots 63 22 = 52957.
proof. by rewrite /roots /decode /= layer6_twiddle_value_22 /=. qed.
lemma layer6_root_spec_22 : roots 63 22 = root_spec 86.
proof. rewrite layer6_root_22 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_23 : W32.to_sint (twiddle 87) = 1806.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_23 : roots 63 23 = 33786.
proof. by rewrite /roots /decode /= layer6_twiddle_value_23 /=. qed.
lemma layer6_root_spec_23 : roots 63 23 = root_spec 87.
proof. rewrite layer6_root_23 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_24 : W32.to_sint (twiddle 88) = -5342.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_24 : roots 63 24 = 50737.
proof. by rewrite /roots /decode /= layer6_twiddle_value_24 /=. qed.
lemma layer6_root_spec_24 : roots 63 24 = root_spec 88.
proof. rewrite layer6_root_24 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_25 : W32.to_sint (twiddle 89) = 9790.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_25 : roots 63 25 = 12542.
proof. by rewrite /roots /decode /= layer6_twiddle_value_25 /=. qed.
lemma layer6_root_spec_25 : roots 63 25 = root_spec 89.
proof. rewrite layer6_root_25 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_26 : W32.to_sint (twiddle 90) = 29068.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_26 : roots 63 26 = 46122.
proof. by rewrite /roots /decode /= layer6_twiddle_value_26 /=. qed.
lemma layer6_root_spec_26 : roots 63 26 = root_spec 90.
proof. rewrite layer6_root_26 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_27 : W32.to_sint (twiddle 91) = 16507.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_27 : roots 63 27 = 20106.
proof. by rewrite /roots /decode /= layer6_twiddle_value_27 /=. qed.
lemma layer6_root_spec_27 : roots 63 27 = root_spec 91.
proof. rewrite layer6_root_27 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_28 : W32.to_sint (twiddle 92) = -29051.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_28 : roots 63 28 = 36284.
proof. by rewrite /roots /decode /= layer6_twiddle_value_28 /=. qed.
lemma layer6_root_spec_28 : roots 63 28 = root_spec 92.
proof. rewrite layer6_root_28 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_29 : W32.to_sint (twiddle 93) = 22131.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_29 : roots 63 29 = 49874.
proof. by rewrite /roots /decode /= layer6_twiddle_value_29 /=. qed.
lemma layer6_root_spec_29 : roots 63 29 = root_spec 93.
proof. rewrite layer6_root_29 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_30 : W32.to_sint (twiddle 94) = 6759.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_30 : roots 63 30 = 59360.
proof. by rewrite /roots /decode /= layer6_twiddle_value_30 /=. qed.
lemma layer6_root_spec_30 : roots 63 30 = root_spec 94.
proof. rewrite layer6_root_30 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_31 : W32.to_sint (twiddle 95) = 15510.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_31 : roots 63 31 = 40891.
proof. by rewrite /roots /decode /= layer6_twiddle_value_31 /=. qed.
lemma layer6_root_spec_31 : roots 63 31 = root_spec 95.
proof. rewrite layer6_root_31 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_32 : W32.to_sint (twiddle 96) = -14941.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_32 : roots 63 32 = 49484.
proof. by rewrite /roots /decode /= layer6_twiddle_value_32 /=. qed.
lemma layer6_root_spec_32 : roots 63 32 = root_spec 96.
proof. rewrite layer6_root_32 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_33 : W32.to_sint (twiddle 97) = 28710.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_33 : roots 63 33 = 7061.
proof. by rewrite /roots /decode /= layer6_twiddle_value_33 /=. qed.
lemma layer6_root_spec_33 : roots 63 33 = root_spec 97.
proof. rewrite layer6_root_33 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_34 : W32.to_sint (twiddle 98) = 1160.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_34 : roots 63 34 = 63495.
proof. by rewrite /roots /decode /= layer6_twiddle_value_34 /=. qed.
lemma layer6_root_spec_34 : roots 63 34 = root_spec 98.
proof. rewrite layer6_root_34 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_35 : W32.to_sint (twiddle 99) = -31327.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_35 : roots 63 35 = 61862.
proof. by rewrite /roots /decode /= layer6_twiddle_value_35 /=. qed.
lemma layer6_root_spec_35 : roots 63 35 = root_spec 99.
proof. rewrite layer6_root_35 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_36 : W32.to_sint (twiddle 100) = 24985.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_36 : roots 63 36 = 52041.
proof. by rewrite /roots /decode /= layer6_twiddle_value_36 /=. qed.
lemma layer6_root_spec_36 : roots 63 36 = root_spec 100.
proof. rewrite layer6_root_36 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_37 : W32.to_sint (twiddle 101) = 11261.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_37 : roots 63 37 = 4911.
proof. by rewrite /roots /decode /= layer6_twiddle_value_37 /=. qed.
lemma layer6_root_spec_37 : roots 63 37 = root_spec 101.
proof. rewrite layer6_root_37 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_38 : W32.to_sint (twiddle 102) = -10623.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_38 : roots 63 38 = 13883.
proof. by rewrite /roots /decode /= layer6_twiddle_value_38 /=. qed.
lemma layer6_root_spec_38 : roots 63 38 = root_spec 102.
proof. rewrite layer6_root_38 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_39 : W32.to_sint (twiddle 103) = -27727.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_39 : roots 63 39 = 40906.
proof. by rewrite /roots /decode /= layer6_twiddle_value_39 /=. qed.
lemma layer6_root_spec_39 : roots 63 39 = root_spec 103.
proof. rewrite layer6_root_39 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_40 : W32.to_sint (twiddle 104) = 21502.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_40 : roots 63 40 = 32963.
proof. by rewrite /roots /decode /= layer6_twiddle_value_40 /=. qed.
lemma layer6_root_spec_40 : roots 63 40 = root_spec 104.
proof. rewrite layer6_root_40 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_41 : W32.to_sint (twiddle 105) = 18731.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_41 : roots 63 41 = 19489.
proof. by rewrite /roots /decode /= layer6_twiddle_value_41 /=. qed.
lemma layer6_root_spec_41 : roots 63 41 = root_spec 105.
proof. rewrite layer6_root_41 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_42 : W32.to_sint (twiddle 106) = -16186.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_42 : roots 63 42 = 25550.
proof. by rewrite /roots /decode /= layer6_twiddle_value_42 /=. qed.
lemma layer6_root_spec_42 : roots 63 42 = root_spec 106.
proof. rewrite layer6_root_42 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_43 : W32.to_sint (twiddle 107) = -4127.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_43 : roots 63 43 = 46890.
proof. by rewrite /roots /decode /= layer6_twiddle_value_43 /=. qed.
lemma layer6_root_spec_43 : roots 63 43 = root_spec 107.
proof. rewrite layer6_root_43 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_44 : W32.to_sint (twiddle 108) = -18832.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_44 : roots 63 44 = 52565.
proof. by rewrite /roots /decode /= layer6_twiddle_value_44 /=. qed.
lemma layer6_root_spec_44 : roots 63 44 = root_spec 108.
proof. rewrite layer6_root_44 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_45 : W32.to_sint (twiddle 109) = 12050.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_45 : roots 63 45 = 19457.
proof. by rewrite /roots /decode /= layer6_twiddle_value_45 /=. qed.
lemma layer6_root_spec_45 : roots 63 45 = root_spec 109.
proof. rewrite layer6_root_45 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_46 : W32.to_sint (twiddle 110) = -14501.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_46 : roots 63 46 = 26852.
proof. by rewrite /roots /decode /= layer6_twiddle_value_46 /=. qed.
lemma layer6_root_spec_46 : roots 63 46 = root_spec 110.
proof. rewrite layer6_root_46 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_47 : W32.to_sint (twiddle 111) = 7929.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_47 : roots 63 47 = 46098.
proof. by rewrite /roots /decode /= layer6_twiddle_value_47 /=. qed.
lemma layer6_root_spec_47 : roots 63 47 = root_spec 111.
proof. rewrite layer6_root_47 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_48 : W32.to_sint (twiddle 112) = 29563.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_48 : roots 63 48 = 20661.
proof. by rewrite /roots /decode /= layer6_twiddle_value_48 /=. qed.
lemma layer6_root_spec_48 : roots 63 48 = root_spec 112.
proof. rewrite layer6_root_48 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_49 : W32.to_sint (twiddle 113) = -31064.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_49 : roots 63 49 = 23702.
proof. by rewrite /roots /decode /= layer6_twiddle_value_49 /=. qed.
lemma layer6_root_spec_49 : roots 63 49 = root_spec 113.
proof. rewrite layer6_root_49 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_50 : W32.to_sint (twiddle 114) = 5913.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_50 : roots 63 50 = 11384.
proof. by rewrite /roots /decode /= layer6_twiddle_value_50 /=. qed.
lemma layer6_root_spec_50 : roots 63 50 = root_spec 114.
proof. rewrite layer6_root_50 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_51 : W32.to_sint (twiddle 115) = 5322.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_51 : roots 63 51 = 38264.
proof. by rewrite /roots /decode /= layer6_twiddle_value_51 /=. qed.
lemma layer6_root_spec_51 : roots 63 51 = root_spec 115.
proof. rewrite layer6_root_51 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_52 : W32.to_sint (twiddle 116) = -16405.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_52 : roots 63 52 = 22739.
proof. by rewrite /roots /decode /= layer6_twiddle_value_52 /=. qed.
lemma layer6_root_spec_52 : roots 63 52 = root_spec 116.
proof. rewrite layer6_root_52 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_53 : W32.to_sint (twiddle 117) = 2844.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_53 : roots 63 53 = 14411.
proof. by rewrite /roots /decode /= layer6_twiddle_value_53 /=. qed.
lemma layer6_root_spec_53 : roots 63 53 = root_spec 117.
proof. rewrite layer6_root_53 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_54 : W32.to_sint (twiddle 118) = 29439.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_54 : roots 63 54 = 30558.
proof. by rewrite /roots /decode /= layer6_twiddle_value_54 /=. qed.
lemma layer6_root_spec_54 : roots 63 54 = root_spec 118.
proof. rewrite layer6_root_54 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_55 : W32.to_sint (twiddle 119) = 5876.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_55 : roots 63 55 = 17979.
proof. by rewrite /roots /decode /= layer6_twiddle_value_55 /=. qed.
lemma layer6_root_spec_55 : roots 63 55 = root_spec 119.
proof. rewrite layer6_root_55 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_56 : W32.to_sint (twiddle 120) = -9522.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_56 : roots 63 56 = 7689.
proof. by rewrite /roots /decode /= layer6_twiddle_value_56 /=. qed.
lemma layer6_root_spec_56 : roots 63 56 = root_spec 120.
proof. rewrite layer6_root_56 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_57 : W32.to_sint (twiddle 121) = -18586.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_57 : roots 63 57 = 61025.
proof. by rewrite /roots /decode /= layer6_twiddle_value_57 /=. qed.
lemma layer6_root_spec_57 : roots 63 57 = root_spec 121.
proof. rewrite layer6_root_57 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_58 : W32.to_sint (twiddle 122) = -9874.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_58 : roots 63 58 = 12892.
proof. by rewrite /roots /decode /= layer6_twiddle_value_58 /=. qed.
lemma layer6_root_spec_58 : roots 63 58 = root_spec 122.
proof. rewrite layer6_root_58 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_59 : W32.to_sint (twiddle 123) = 23844.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_59 : roots 63 59 = 42698.
proof. by rewrite /roots /decode /= layer6_twiddle_value_59 /=. qed.
lemma layer6_root_spec_59 : roots 63 59 = root_spec 123.
proof. rewrite layer6_root_59 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_60 : W32.to_sint (twiddle 124) = 30362.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_60 : roots 63 60 = 22963.
proof. by rewrite /roots /decode /= layer6_twiddle_value_60 /=. qed.
lemma layer6_root_spec_60 : roots 63 60 = root_spec 124.
proof. rewrite layer6_root_60 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_61 : W32.to_sint (twiddle 125) = -21442.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_61 : roots 63 61 = 22599.
proof. by rewrite /roots /decode /= layer6_twiddle_value_61 /=. qed.
lemma layer6_root_spec_61 : roots 63 61 = root_spec 125.
proof. rewrite layer6_root_61 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_62 : W32.to_sint (twiddle 126) = 9560.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_62 : roots 63 62 = 36102.
proof. by rewrite /roots /decode /= layer6_twiddle_value_62 /=. qed.
lemma layer6_root_spec_62 : roots 63 62 = root_spec 126.
proof. rewrite layer6_root_62 /root_spec /reverse8; by simplify. qed.

lemma layer6_twiddle_value_63 : W32.to_sint (twiddle 127) = 17671.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_root_63 : roots 63 63 = 27093.
proof. by rewrite /roots /decode /= layer6_twiddle_value_63 /=. qed.
lemma layer6_root_spec_63 : roots 63 63 = root_spec 127.
proof. rewrite layer6_root_63 /root_spec /reverse8; by simplify. qed.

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

lemma layer6_layer_functional (ap : BArray1024.t) :
  Layer6.input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=2 /\ zetasctr=63 ==>
    Layer6.Shared.stage ap res.`1 2 64 (HAETAELayer.roots 63) /\
    Layer6.output_bound res.`1 /\ res.`2=127 /\ res.`3=1].
proof.
move=> Hi.
have H := Layer6.layer_functional ap 2 64 63
  layer6_admissible _ _ _ _ layer6_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer6_layer_call (ap : BArray1024.t) :
  hoare [HAETAELayerView.layer :
    rp=ap /\ len=2 /\ zetasctr=63 /\ Layer6.input_bound ap ==>
    Layer6.Shared.stage ap res.`1 2 64 (HAETAELayer.roots 63) /\
    Layer6.output_bound res.`1 /\ res.`2=127 /\ res.`3=1].
proof.
case (Layer6.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer6_layer_functional ap Hi) => /#.
qed.
lemma layer6_layer_total (ap : BArray1024.t) :
  Layer6.input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=2 /\ zetasctr=63 ==>
    Layer6.Shared.stage ap res.`1 2 64 (HAETAELayer.roots 63) /\
    Layer6.output_bound res.`1 /\ res.`2=127 /\ res.`3=1] = 1%r.
proof.
move=> Hi.
have H := Layer6.layer_total ap 2 64 63
  layer6_admissible _ _ _ _ layer6_twiddles Hi; first 4 done.
exact H.
qed.
