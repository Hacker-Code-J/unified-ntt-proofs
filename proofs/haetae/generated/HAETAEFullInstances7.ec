(* Generated instance 7 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget HAETAELayer HAETAELayerView HAETAEFullView.

clone LayerBounds as Layer7 with
  op input_limit <- 8388608,
  op output_limit <- 16777216.
lemma layer7_admissible : Layer7.admissible.
proof. by rewrite /Layer7.admissible /=. qed.

lemma layer7_twiddle_value_0 : W32.to_sint (twiddle 128) = -27989.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_0 : roots 127 0 = 426.
proof. by rewrite /roots /decode /= layer7_twiddle_value_0 /=. qed.
lemma layer7_root_spec_0 : roots 127 0 = root_spec 128.
proof. rewrite layer7_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_1 : W32.to_sint (twiddle 129) = 3350.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_1 : roots 127 1 = 27092.
proof. by rewrite /roots /decode /= layer7_twiddle_value_1 /=. qed.
lemma layer7_root_spec_1 : roots 127 1 = root_spec 129.
proof. rewrite layer7_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_2 : W32.to_sint (twiddle 130) = 787.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_2 : roots 127 2 = 42800.
proof. by rewrite /roots /decode /= layer7_twiddle_value_2 /=. qed.
lemma layer7_root_spec_2 : roots 127 2 = root_spec 130.
proof. rewrite layer7_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_3 : W32.to_sint (twiddle 131) = -13857.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_3 : roots 127 3 = 25397.
proof. by rewrite /roots /decode /= layer7_twiddle_value_3 /=. qed.
lemma layer7_root_spec_3 : roots 127 3 = root_spec 131.
proof. rewrite layer7_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_4 : W32.to_sint (twiddle 132) = 1657.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_4 : roots 127 4 = 9780.
proof. by rewrite /roots /decode /= layer7_twiddle_value_4 /=. qed.
lemma layer7_root_spec_4 : roots 127 4 = root_spec 132.
proof. rewrite layer7_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_5 : W32.to_sint (twiddle 133) = -21224.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_5 : roots 127 5 = 39537.
proof. by rewrite /roots /decode /= layer7_twiddle_value_5 /=. qed.
lemma layer7_root_spec_5 : roots 127 5 = root_spec 133.
proof. rewrite layer7_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_6 : W32.to_sint (twiddle 134) = -7374.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_6 : roots 127 6 = 48516.
proof. by rewrite /roots /decode /= layer7_twiddle_value_6 /=. qed.
lemma layer7_root_spec_6 : roots 127 6 = root_spec 134.
proof. rewrite layer7_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_7 : W32.to_sint (twiddle 135) = -9190.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_7 : roots 127 7 = 26974.
proof. by rewrite /roots /decode /= layer7_twiddle_value_7 /=. qed.
lemma layer7_root_spec_7 : roots 127 7 = root_spec 135.
proof. rewrite layer7_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_8 : W32.to_sint (twiddle 136) = 2464.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_8 : roots 127 8 = 28092.
proof. by rewrite /roots /decode /= layer7_twiddle_value_8 /=. qed.
lemma layer7_root_spec_8 : roots 127 8 = root_spec 136.
proof. rewrite layer7_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_9 : W32.to_sint (twiddle 137) = 25555.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_9 : roots 127 9 = 63776.
proof. by rewrite /roots /decode /= layer7_twiddle_value_9 /=. qed.
lemma layer7_root_spec_9 : roots 127 9 = root_spec 137.
proof. rewrite layer7_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_10 : W32.to_sint (twiddle 138) = -3529.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_10 : roots 127 10 = 50147.
proof. by rewrite /roots /decode /= layer7_twiddle_value_10 /=. qed.
lemma layer7_root_spec_10 : roots 127 10 = root_spec 138.
proof. rewrite layer7_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_11 : W32.to_sint (twiddle 139) = -28772.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_11 : roots 127 11 = 30144.
proof. by rewrite /roots /decode /= layer7_twiddle_value_11 /=. qed.
lemma layer7_root_spec_11 : roots 127 11 = root_spec 139.
proof. rewrite layer7_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_12 : W32.to_sint (twiddle 140) = 16588.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_12 : roots 127 12 = 37053.
proof. by rewrite /roots /decode /= layer7_twiddle_value_12 /=. qed.
lemma layer7_root_spec_12 : roots 127 12 = root_spec 140.
proof. rewrite layer7_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_13 : W32.to_sint (twiddle 141) = -15739.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_13 : roots 127 13 = 33055.
proof. by rewrite /roots /decode /= layer7_twiddle_value_13 /=. qed.
lemma layer7_root_spec_13 : roots 127 13 = root_spec 141.
proof. rewrite layer7_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_14 : W32.to_sint (twiddle 142) = 23475.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_14 : roots 127 14 = 30008.
proof. by rewrite /roots /decode /= layer7_twiddle_value_14 /=. qed.
lemma layer7_root_spec_14 : roots 127 14 = root_spec 142.
proof. rewrite layer7_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_15 : W32.to_sint (twiddle 143) = 13666.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_15 : roots 127 15 = 27827.
proof. by rewrite /roots /decode /= layer7_twiddle_value_15 /=. qed.
lemma layer7_root_spec_15 : roots 127 15 = root_spec 143.
proof. rewrite layer7_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_16 : W32.to_sint (twiddle 144) = 5764.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_16 : roots 127 16 = 51891.
proof. by rewrite /roots /decode /= layer7_twiddle_value_16 /=. qed.
lemma layer7_root_spec_16 : roots 127 16 = root_spec 144.
proof. rewrite layer7_root_16 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_17 : W32.to_sint (twiddle 145) = 30980.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_17 : roots 127 17 = 1732.
proof. by rewrite /roots /decode /= layer7_twiddle_value_17 /=. qed.
lemma layer7_root_spec_17 : roots 127 17 = root_spec 145.
proof. rewrite layer7_root_17 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_18 : W32.to_sint (twiddle 146) = 13633.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_18 : roots 127 18 = 42427.
proof. by rewrite /roots /decode /= layer7_twiddle_value_18 /=. qed.
lemma layer7_root_spec_18 : roots 127 18 = root_spec 146.
proof. rewrite layer7_root_18 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_19 : W32.to_sint (twiddle 147) = -7401.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_19 : roots 127 19 = 42867.
proof. by rewrite /roots /decode /= layer7_twiddle_value_19 /=. qed.
lemma layer7_root_spec_19 : roots 127 19 = root_spec 147.
proof. rewrite layer7_root_19 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_20 : W32.to_sint (twiddle 148) = -30317.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_20 : roots 127 20 = 50965.
proof. by rewrite /roots /decode /= layer7_twiddle_value_20 /=. qed.
lemma layer7_root_spec_20 : roots 127 20 = root_spec 148.
proof. rewrite layer7_root_20 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_21 : W32.to_sint (twiddle 149) = 28847.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_21 : roots 127 21 = 7052.
proof. by rewrite /roots /decode /= layer7_twiddle_value_21 /=. qed.
lemma layer7_root_spec_21 : roots 127 21 = root_spec 149.
proof. rewrite layer7_root_21 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_22 : W32.to_sint (twiddle 150) = 7682.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_22 : roots 127 22 = 51765.
proof. by rewrite /roots /decode /= layer7_twiddle_value_22 /=. qed.
lemma layer7_root_spec_22 : roots 127 22 = root_spec 150.
proof. rewrite layer7_root_22 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_23 : W32.to_sint (twiddle 151) = -11808.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_23 : roots 127 23 = 45511.
proof. by rewrite /roots /decode /= layer7_twiddle_value_23 /=. qed.
lemma layer7_root_spec_23 : roots 127 23 = root_spec 151.
proof. rewrite layer7_root_23 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_24 : W32.to_sint (twiddle 152) = -8796.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_24 : roots 127 24 = 9054.
proof. by rewrite /roots /decode /= layer7_twiddle_value_24 /=. qed.
lemma layer7_root_spec_24 : roots 127 24 = root_spec 152.
proof. rewrite layer7_root_24 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_25 : W32.to_sint (twiddle 153) = 14864.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_25 : roots 127 25 = 6087.
proof. by rewrite /roots /decode /= layer7_twiddle_value_25 /=. qed.
lemma layer7_root_spec_25 : roots 127 25 = root_spec 153.
proof. rewrite layer7_root_25 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_26 : W32.to_sint (twiddle 154) = -24162.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_26 : roots 127 26 = 62804.
proof. by rewrite /roots /decode /= layer7_twiddle_value_26 /=. qed.
lemma layer7_root_spec_26 : roots 127 26 = root_spec 154.
proof. rewrite layer7_root_26 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_27 : W32.to_sint (twiddle 155) = -19194.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_27 : roots 127 27 = 5499.
proof. by rewrite /roots /decode /= layer7_twiddle_value_27 /=. qed.
lemma layer7_root_spec_27 : roots 127 27 = root_spec 155.
proof. rewrite layer7_root_27 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_28 : W32.to_sint (twiddle 156) = 689.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_28 : roots 127 28 = 7960.
proof. by rewrite /roots /decode /= layer7_twiddle_value_28 /=. qed.
lemma layer7_root_spec_28 : roots 127 28 = root_spec 156.
proof. rewrite layer7_root_28 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_29 : W32.to_sint (twiddle 157) = -1311.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_29 : roots 127 29 = 5266.
proof. by rewrite /roots /decode /= layer7_twiddle_value_29 /=. qed.
lemma layer7_root_spec_29 : roots 127 29 = root_spec 157.
proof. rewrite layer7_root_29 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_30 : W32.to_sint (twiddle 158) = -31332.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_30 : roots 127 30 = 3471.
proof. by rewrite /roots /decode /= layer7_twiddle_value_30 /=. qed.
lemma layer7_root_spec_30 : roots 127 30 = root_spec 158.
proof. rewrite layer7_root_30 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_31 : W32.to_sint (twiddle 159) = -16319.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_31 : roots 127 31 = 33564.
proof. by rewrite /roots /decode /= layer7_twiddle_value_31 /=. qed.
lemma layer7_root_spec_31 : roots 127 31 = root_spec 159.
proof. rewrite layer7_root_31 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_32 : W32.to_sint (twiddle 160) = 1025.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_32 : roots 127 32 = 35250.
proof. by rewrite /roots /decode /= layer7_twiddle_value_32 /=. qed.
lemma layer7_root_spec_32 : roots 127 32 = root_spec 160.
proof. rewrite layer7_root_32 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_33 : W32.to_sint (twiddle 161) = 10971.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_33 : roots 127 33 = 37422.
proof. by rewrite /roots /decode /= layer7_twiddle_value_33 /=. qed.
lemma layer7_root_spec_33 : roots 127 33 = root_spec 161.
proof. rewrite layer7_root_33 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_34 : W32.to_sint (twiddle 162) = -23016.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_34 : roots 127 34 = 1512.
proof. by rewrite /roots /decode /= layer7_twiddle_value_34 /=. qed.
lemma layer7_root_spec_34 : roots 127 34 = root_spec 162.
proof. rewrite layer7_root_34 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_35 : W32.to_sint (twiddle 163) = -2648.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_35 : roots 127 35 = 55269.
proof. by rewrite /roots /decode /= layer7_twiddle_value_35 /=. qed.
lemma layer7_root_spec_35 : roots 127 35 = root_spec 163.
proof. rewrite layer7_root_35 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_36 : W32.to_sint (twiddle 164) = -21900.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_36 : roots 127 36 = 41465.
proof. by rewrite /roots /decode /= layer7_twiddle_value_36 /=. qed.
lemma layer7_root_spec_36 : roots 127 36 = root_spec 164.
proof. rewrite layer7_root_36 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_37 : W32.to_sint (twiddle 165) = -12543.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_37 : roots 127 37 = 42263.
proof. by rewrite /roots /decode /= layer7_twiddle_value_37 /=. qed.
lemma layer7_root_spec_37 : roots 127 37 = root_spec 165.
proof. rewrite layer7_root_37 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_38 : W32.to_sint (twiddle 166) = -25921.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_38 : roots 127 38 = 10179.
proof. by rewrite /roots /decode /= layer7_twiddle_value_38 /=. qed.
lemma layer7_root_spec_38 : roots 127 38 = root_spec 166.
proof. rewrite layer7_root_38 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_39 : W32.to_sint (twiddle 167) = 28254.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_39 : roots 127 39 = 62186.
proof. by rewrite /roots /decode /= layer7_twiddle_value_39 /=. qed.
lemma layer7_root_spec_39 : roots 127 39 = root_spec 167.
proof. rewrite layer7_root_39 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_40 : W32.to_sint (twiddle 168) = 28521.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_40 : roots 127 40 = 32031.
proof. by rewrite /roots /decode /= layer7_twiddle_value_40 /=. qed.
lemma layer7_root_spec_40 : roots 127 40 = root_spec 168.
proof. rewrite layer7_root_40 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_41 : W32.to_sint (twiddle 169) = -16160.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_41 : roots 127 41 = 45326.
proof. by rewrite /roots /decode /= layer7_twiddle_value_41 /=. qed.
lemma layer7_root_spec_41 : roots 127 41 = root_spec 169.
proof. rewrite layer7_root_41 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_42 : W32.to_sint (twiddle 170) = 12380.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_42 : roots 127 42 = 2483.
proof. by rewrite /roots /decode /= layer7_twiddle_value_42 /=. qed.
lemma layer7_root_spec_42 : roots 127 42 = root_spec 170.
proof. rewrite layer7_root_42 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_43 : W32.to_sint (twiddle 171) = -12882.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_43 : roots 127 43 = 57354.
proof. by rewrite /roots /decode /= layer7_twiddle_value_43 /=. qed.
lemma layer7_root_spec_43 : roots 127 43 = root_spec 171.
proof. rewrite layer7_root_43 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_44 : W32.to_sint (twiddle 172) = -30332.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_44 : roots 127 44 = 4818.
proof. by rewrite /roots /decode /= layer7_twiddle_value_44 /=. qed.
lemma layer7_root_spec_44 : roots 127 44 = root_spec 172.
proof. rewrite layer7_root_44 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_45 : W32.to_sint (twiddle 173) = -16630.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_45 : roots 127 45 = 40177.
proof. by rewrite /roots /decode /= layer7_twiddle_value_45 /=. qed.
lemma layer7_root_spec_45 : roots 127 45 = root_spec 173.
proof. rewrite layer7_root_45 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_46 : W32.to_sint (twiddle 174) = 23439.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_46 : roots 127 46 = 22476.
proof. by rewrite /roots /decode /= layer7_twiddle_value_46 /=. qed.
lemma layer7_root_spec_46 : roots 127 46 = root_spec 174.
proof. rewrite layer7_root_46 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_47 : W32.to_sint (twiddle 175) = 7742.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_47 : roots 127 47 = 42814.
proof. by rewrite /roots /decode /= layer7_twiddle_value_47 /=. qed.
lemma layer7_root_spec_47 : roots 127 47 = root_spec 175.
proof. rewrite layer7_root_47 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_48 : W32.to_sint (twiddle 176) = 17182.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_48 : roots 127 48 = 32305.
proof. by rewrite /roots /decode /= layer7_twiddle_value_48 /=. qed.
lemma layer7_root_spec_48 : roots 127 48 = root_spec 176.
proof. rewrite layer7_root_48 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_49 : W32.to_sint (twiddle 177) = 17494.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_49 : roots 127 49 = 11565.
proof. by rewrite /roots /decode /= layer7_twiddle_value_49 /=. qed.
lemma layer7_root_spec_49 : roots 127 49 = root_spec 177.
proof. rewrite layer7_root_49 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_50 : W32.to_sint (twiddle 178) = 5920.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_50 : roots 127 50 = 41521.
proof. by rewrite /roots /decode /= layer7_twiddle_value_50 /=. qed.
lemma layer7_root_spec_50 : roots 127 50 = root_spec 178.
proof. rewrite layer7_root_50 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_51 : W32.to_sint (twiddle 179) = 13642.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_51 : roots 127 51 = 44310.
proof. by rewrite /roots /decode /= layer7_twiddle_value_51 /=. qed.
lemma layer7_root_spec_51 : roots 127 51 = root_spec 179.
proof. rewrite layer7_root_51 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_52 : W32.to_sint (twiddle 180) = 7382.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_52 : roots 127 52 = 32007.
proof. by rewrite /roots /decode /= layer7_twiddle_value_52 /=. qed.
lemma layer7_root_spec_52 : roots 127 52 = root_spec 180.
proof. rewrite layer7_root_52 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_53 : W32.to_sint (twiddle 181) = -18166.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_53 : roots 127 53 = 62881.
proof. by rewrite /roots /decode /= layer7_twiddle_value_53 /=. qed.
lemma layer7_root_spec_53 : roots 127 53 = root_spec 181.
proof. rewrite layer7_root_53 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_54 : W32.to_sint (twiddle 182) = 21422.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_54 : roots 127 54 = 1889.
proof. by rewrite /roots /decode /= layer7_twiddle_value_54 /=. qed.
lemma layer7_root_spec_54 : roots 127 54 = root_spec 182.
proof. rewrite layer7_root_54 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_55 : W32.to_sint (twiddle 183) = -30274.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_55 : roots 127 55 = 24121.
proof. by rewrite /roots /decode /= layer7_twiddle_value_55 /=. qed.
lemma layer7_root_spec_55 : roots 127 55 = root_spec 183.
proof. rewrite layer7_root_55 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_56 : W32.to_sint (twiddle 184) = -28190.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_56 : roots 127 56 = 1381.
proof. by rewrite /roots /decode /= layer7_twiddle_value_56 /=. qed.
lemma layer7_root_spec_56 : roots 127 56 = root_spec 184.
proof. rewrite layer7_root_56 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_57 : W32.to_sint (twiddle 185) = 13283.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_57 : roots 127 57 = 19376.
proof. by rewrite /roots /decode /= layer7_twiddle_value_57 /=. qed.
lemma layer7_root_spec_57 : roots 127 57 = root_spec 185.
proof. rewrite layer7_root_57 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_58 : W32.to_sint (twiddle 186) = -20316.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_58 : roots 127 58 = 50308.
proof. by rewrite /roots /decode /= layer7_twiddle_value_58 /=. qed.
lemma layer7_root_spec_58 : roots 127 58 = root_spec 186.
proof. rewrite layer7_root_58 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_59 : W32.to_sint (twiddle 187) = -9939.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_59 : roots 127 59 = 27965.
proof. by rewrite /roots /decode /= layer7_twiddle_value_59 /=. qed.
lemma layer7_root_spec_59 : roots 127 59 = root_spec 187.
proof. rewrite layer7_root_59 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_60 : W32.to_sint (twiddle 188) = 10672.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_60 : roots 127 60 = 3537.
proof. by rewrite /roots /decode /= layer7_twiddle_value_60 /=. qed.
lemma layer7_root_spec_60 : roots 127 60 = root_spec 188.
proof. rewrite layer7_root_60 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_61 : W32.to_sint (twiddle 189) = 21454.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_61 : roots 127 61 = 1416.
proof. by rewrite /roots /decode /= layer7_twiddle_value_61 /=. qed.
lemma layer7_root_spec_61 : roots 127 61 = root_spec 189.
proof. rewrite layer7_root_61 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_62 : W32.to_sint (twiddle 190) = 6080.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_62 : roots 127 62 = 39156.
proof. by rewrite /roots /decode /= layer7_twiddle_value_62 /=. qed.
lemma layer7_root_spec_62 : roots 127 62 = root_spec 190.
proof. rewrite layer7_root_62 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_63 : W32.to_sint (twiddle 191) = -17374.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_63 : roots 127 63 = 35046.
proof. by rewrite /roots /decode /= layer7_twiddle_value_63 /=. qed.
lemma layer7_root_spec_63 : roots 127 63 = root_spec 191.
proof. rewrite layer7_root_63 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_64 : W32.to_sint (twiddle 192) = -29735.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_64 : roots 127 64 = 22202.
proof. by rewrite /roots /decode /= layer7_twiddle_value_64 /=. qed.
lemma layer7_root_spec_64 : roots 127 64 = root_spec 192.
proof. rewrite layer7_root_64 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_65 : W32.to_sint (twiddle 193) = -25912.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_65 : roots 127 65 = 12062.
proof. by rewrite /roots /decode /= layer7_twiddle_value_65 /=. qed.
lemma layer7_root_spec_65 : roots 127 65 = root_spec 193.
proof. rewrite layer7_root_65 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_66 : W32.to_sint (twiddle 194) = -10170.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_66 : roots 127 66 = 1139.
proof. by rewrite /roots /decode /= layer7_twiddle_value_66 /=. qed.
lemma layer7_root_spec_66 : roots 127 66 = root_spec 194.
proof. rewrite layer7_root_66 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_67 : W32.to_sint (twiddle 195) = 3808.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_67 : roots 127 67 = 8226.
proof. by rewrite /roots /decode /= layer7_twiddle_value_67 /=. qed.
lemma layer7_root_spec_67 : roots 127 67 = root_spec 195.
proof. rewrite layer7_root_67 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_68 : W32.to_sint (twiddle 196) = 10639.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_68 : roots 127 68 = 18137.
proof. by rewrite /roots /decode /= layer7_twiddle_value_68 /=. qed.
lemma layer7_root_spec_68 : roots 127 68 = root_spec 196.
proof. rewrite layer7_root_68 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_69 : W32.to_sint (twiddle 197) = -26985.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_69 : roots 127 69 = 9778.
proof. by rewrite /roots /decode /= layer7_twiddle_value_69 /=. qed.
lemma layer7_root_spec_69 : roots 127 69 = root_spec 197.
proof. rewrite layer7_root_69 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_70 : W32.to_sint (twiddle 198) = -10865.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_70 : roots 127 70 = 13428.
proof. by rewrite /roots /decode /= layer7_twiddle_value_70 /=. qed.
lemma layer7_root_spec_70 : roots 127 70 = root_spec 198.
proof. rewrite layer7_root_70 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_71 : W32.to_sint (twiddle 199) = 25636.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_71 : roots 127 71 = 16210.
proof. by rewrite /roots /decode /= layer7_twiddle_value_71 /=. qed.
lemma layer7_root_spec_71 : roots 127 71 = root_spec 199.
proof. rewrite layer7_root_71 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_72 : W32.to_sint (twiddle 200) = 17261.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_72 : roots 127 72 = 12993.
proof. by rewrite /roots /decode /= layer7_twiddle_value_72 /=. qed.
lemma layer7_root_spec_72 : roots 127 72 = root_spec 200.
proof. rewrite layer7_root_72 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_73 : W32.to_sint (twiddle 201) = -26851.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_73 : roots 127 73 = 52150.
proof. by rewrite /roots /decode /= layer7_twiddle_value_73 /=. qed.
lemma layer7_root_spec_73 : roots 127 73 = root_spec 201.
proof. rewrite layer7_root_73 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_74 : W32.to_sint (twiddle 202) = -8253.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_74 : roots 127 74 = 15140.
proof. by rewrite /roots /decode /= layer7_twiddle_value_74 /=. qed.
lemma layer7_root_spec_74 : roots 127 74 = root_spec 202.
proof. rewrite layer7_root_74 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_75 : W32.to_sint (twiddle 203) = -3304.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_75 : roots 127 75 = 32709.
proof. by rewrite /roots /decode /= layer7_twiddle_value_75 /=. qed.
lemma layer7_root_spec_75 : roots 127 75 = root_spec 203.
proof. rewrite layer7_root_75 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_76 : W32.to_sint (twiddle 204) = 18282.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_76 : roots 127 76 = 40238.
proof. by rewrite /roots /decode /= layer7_twiddle_value_76 /=. qed.
lemma layer7_root_spec_76 : roots 127 76 = root_spec 204.
proof. rewrite layer7_root_76 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_77 : W32.to_sint (twiddle 205) = -2202.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_77 : roots 127 77 = 12388.
proof. by rewrite /roots /decode /= layer7_twiddle_value_77 /=. qed.
lemma layer7_root_spec_77 : roots 127 77 = root_spec 205.
proof. rewrite layer7_root_77 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_78 : W32.to_sint (twiddle 206) = -31368.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_78 : roots 127 78 = 60452.
proof. by rewrite /roots /decode /= layer7_twiddle_value_78 /=. qed.
lemma layer7_root_spec_78 : roots 127 78 = root_spec 206.
proof. rewrite layer7_root_78 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_79 : W32.to_sint (twiddle 207) = -22243.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_79 : roots 127 79 = 48551.
proof. by rewrite /roots /decode /= layer7_twiddle_value_79 /=. qed.
lemma layer7_root_spec_79 : roots 127 79 = root_spec 207.
proof. rewrite layer7_root_79 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_80 : W32.to_sint (twiddle 208) = 13882.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_80 : roots 127 80 = 8506.
proof. by rewrite /roots /decode /= layer7_twiddle_value_80 /=. qed.
lemma layer7_root_spec_80 : roots 127 80 = root_spec 208.
proof. rewrite layer7_root_80 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_81 : W32.to_sint (twiddle 209) = 12069.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_81 : roots 127 81 = 9096.
proof. by rewrite /roots /decode /= layer7_twiddle_value_81 /=. qed.
lemma layer7_root_spec_81 : roots 127 81 = root_spec 209.
proof. rewrite layer7_root_81 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_82 : W32.to_sint (twiddle 210) = -11242.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_82 : roots 127 82 = 49241.
proof. by rewrite /roots /decode /= layer7_twiddle_value_82 /=. qed.
lemma layer7_root_spec_82 : roots 127 82 = root_spec 210.
proof. rewrite layer7_root_82 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_83 : W32.to_sint (twiddle 211) = -7729.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_83 : roots 127 83 = 31587.
proof. by rewrite /roots /decode /= layer7_twiddle_value_83 /=. qed.
lemma layer7_root_spec_83 : roots 127 83 = root_spec 211.
proof. rewrite layer7_root_83 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_84 : W32.to_sint (twiddle 212) = -10226.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_84 : roots 127 84 = 18095.
proof. by rewrite /roots /decode /= layer7_twiddle_value_84 /=. qed.
lemma layer7_root_spec_84 : roots 127 84 = root_spec 212.
proof. rewrite layer7_root_84 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_85 : W32.to_sint (twiddle 213) = 1761.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_85 : roots 127 85 = 24371.
proof. by rewrite /roots /decode /= layer7_twiddle_value_85 /=. qed.
lemma layer7_root_spec_85 : roots 127 85 = root_spec 213.
proof. rewrite layer7_root_85 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_86 : W32.to_sint (twiddle 214) = -27298.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_86 : roots 127 86 = 44645.
proof. by rewrite /roots /decode /= layer7_twiddle_value_86 /=. qed.
lemma layer7_root_spec_86 : roots 127 86 = root_spec 214.
proof. rewrite layer7_root_86 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_87 : W32.to_sint (twiddle 215) = -4800.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_87 : roots 127 87 = 6437.
proof. by rewrite /roots /decode /= layer7_twiddle_value_87 /=. qed.
lemma layer7_root_spec_87 : roots 127 87 = root_spec 215.
proof. rewrite layer7_root_87 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_88 : W32.to_sint (twiddle 216) = -17737.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_88 : roots 127 88 = 2107.
proof. by rewrite /roots /decode /= layer7_twiddle_value_88 /=. qed.
lemma layer7_root_spec_88 : roots 127 88 = root_spec 216.
proof. rewrite layer7_root_88 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_89 : W32.to_sint (twiddle 217) = -22805.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_89 : roots 127 89 = 52826.
proof. by rewrite /roots /decode /= layer7_twiddle_value_89 /=. qed.
lemma layer7_root_spec_89 : roots 127 89 = root_spec 217.
proof. rewrite layer7_root_89 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_90 : W32.to_sint (twiddle 218) = -3528.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_90 : roots 127 90 = 36020.
proof. by rewrite /roots /decode /= layer7_twiddle_value_90 /=. qed.
lemma layer7_root_spec_90 : roots 127 90 = root_spec 218.
proof. rewrite layer7_root_90 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_91 : W32.to_sint (twiddle 219) = 65.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_91 : roots 127 91 = 49440.
proof. by rewrite /roots /decode /= layer7_twiddle_value_91 /=. qed.
lemma layer7_root_spec_91 : roots 127 91 = root_spec 219.
proof. rewrite layer7_root_91 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_92 : W32.to_sint (twiddle 220) = 10770.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_92 : roots 127 92 = 38377.
proof. by rewrite /roots /decode /= layer7_twiddle_value_92 /=. qed.
lemma layer7_root_spec_92 : roots 127 92 = root_spec 220.
proof. rewrite layer7_root_92 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_93 : W32.to_sint (twiddle 221) = 8908.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_93 : roots 127 93 = 21547.
proof. by rewrite /roots /decode /= layer7_twiddle_value_93 /=. qed.
lemma layer7_root_spec_93 : roots 127 93 = root_spec 221.
proof. rewrite layer7_root_93 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_94 : W32.to_sint (twiddle 222) = -23751.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_94 : roots 127 94 = 62777.
proof. by rewrite /roots /decode /= layer7_twiddle_value_94 /=. qed.
lemma layer7_root_spec_94 : roots 127 94 = root_spec 222.
proof. rewrite layer7_root_94 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_95 : W32.to_sint (twiddle 223) = 26934.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_95 : roots 127 95 = 1056.
proof. by rewrite /roots /decode /= layer7_twiddle_value_95 /=. qed.
lemma layer7_root_spec_95 : roots 127 95 = root_spec 223.
proof. rewrite layer7_root_95 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_96 : W32.to_sint (twiddle 224) = 21921.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_96 : roots 127 96 = 48946.
proof. by rewrite /roots /decode /= layer7_twiddle_value_96 /=. qed.
lemma layer7_root_spec_96 : roots 127 96 = root_spec 224.
proof. rewrite layer7_root_96 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_97 : W32.to_sint (twiddle 225) = -27010.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_97 : roots 127 97 = 40388.
proof. by rewrite /roots /decode /= layer7_twiddle_value_97 /=. qed.
lemma layer7_root_spec_97 : roots 127 97 = root_spec 225.
proof. rewrite layer7_root_97 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_98 : W32.to_sint (twiddle 226) = -21944.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_98 : roots 127 98 = 17923.
proof. by rewrite /roots /decode /= layer7_twiddle_value_98 /=. qed.
lemma layer7_root_spec_98 : roots 127 98 = root_spec 226.
proof. rewrite layer7_root_98 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_99 : W32.to_sint (twiddle 227) = 8889.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_99 : roots 127 99 = 31908.
proof. by rewrite /roots /decode /= layer7_twiddle_value_99 /=. qed.
lemma layer7_root_spec_99 : roots 127 99 = root_spec 227.
proof. rewrite layer7_root_99 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_100 : W32.to_sint (twiddle 228) = -1035.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_100 : roots 127 100 = 41507.
proof. by rewrite /roots /decode /= layer7_twiddle_value_100 /=. qed.
lemma layer7_root_spec_100 : roots 127 100 = root_spec 228.
proof. rewrite layer7_root_100 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_101 : W32.to_sint (twiddle 229) = 23224.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_101 : roots 127 101 = 27670.
proof. by rewrite /roots /decode /= layer7_twiddle_value_101 /=. qed.
lemma layer7_root_spec_101 : roots 127 101 = root_spec 229.
proof. rewrite layer7_root_101 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_102 : W32.to_sint (twiddle 230) = -9488.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_102 : roots 127 102 = 43475.
proof. by rewrite /roots /decode /= layer7_twiddle_value_102 /=. qed.
lemma layer7_root_spec_102 : roots 127 102 = root_spec 230.
proof. rewrite layer7_root_102 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_103 : W32.to_sint (twiddle 231) = -5823.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_103 : roots 127 103 = 7446.
proof. by rewrite /roots /decode /= layer7_twiddle_value_103 /=. qed.
lemma layer7_root_spec_103 : roots 127 103 = root_spec 231.
proof. rewrite layer7_root_103 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_104 : W32.to_sint (twiddle 232) = -994.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_104 : roots 127 104 = 42917.
proof. by rewrite /roots /decode /= layer7_twiddle_value_104 /=. qed.
lemma layer7_root_spec_104 : roots 127 104 = root_spec 232.
proof. rewrite layer7_root_104 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_105 : W32.to_sint (twiddle 233) = -20206.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_105 : roots 127 105 = 44650.
proof. by rewrite /roots /decode /= layer7_twiddle_value_105 /=. qed.
lemma layer7_root_spec_105 : roots 127 105 = root_spec 233.
proof. rewrite layer7_root_105 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_106 : W32.to_sint (twiddle 234) = 7655.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_106 : roots 127 106 = 46116.
proof. by rewrite /roots /decode /= layer7_twiddle_value_106 /=. qed.
lemma layer7_root_spec_106 : roots 127 106 = root_spec 234.
proof. rewrite layer7_root_106 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_107 : W32.to_sint (twiddle 235) = -16251.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_107 : roots 127 107 = 40623.
proof. by rewrite /roots /decode /= layer7_twiddle_value_107 /=. qed.
lemma layer7_root_spec_107 : roots 127 107 = root_spec 235.
proof. rewrite layer7_root_107 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_108 : W32.to_sint (twiddle 236) = -22820.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_108 : roots 127 108 = 6679.
proof. by rewrite /roots /decode /= layer7_twiddle_value_108 /=. qed.
lemma layer7_root_spec_108 : roots 127 108 = root_spec 236.
proof. rewrite layer7_root_108 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_109 : W32.to_sint (twiddle 237) = -27740.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_109 : roots 127 109 = 31018.
proof. by rewrite /roots /decode /= layer7_twiddle_value_109 /=. qed.
lemma layer7_root_spec_109 : roots 127 109 = root_spec 237.
proof. rewrite layer7_root_109 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_110 : W32.to_sint (twiddle 238) = 15822.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_110 : roots 127 110 = 20151.
proof. by rewrite /roots /decode /= layer7_twiddle_value_110 /=. qed.
lemma layer7_root_spec_110 : roots 127 110 = root_spec 238.
proof. rewrite layer7_root_110 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_111 : W32.to_sint (twiddle 239) = 23078.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_111 : roots 127 111 = 25796.
proof. by rewrite /roots /decode /= layer7_twiddle_value_111 /=. qed.
lemma layer7_root_spec_111 : roots 127 111 = root_spec 239.
proof. rewrite layer7_root_111 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_112 : W32.to_sint (twiddle 240) = 13803.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_112 : roots 127 112 = 27818.
proof. by rewrite /roots /decode /= layer7_twiddle_value_112 /=. qed.
lemma layer7_root_spec_112 : roots 127 112 = root_spec 240.
proof. rewrite layer7_root_112 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_113 : W32.to_sint (twiddle 241) = -8099.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_113 : roots 127 113 = 33024.
proof. by rewrite /roots /decode /= layer7_twiddle_value_113 /=. qed.
lemma layer7_root_spec_113 : roots 127 113 = root_spec 241.
proof. rewrite layer7_root_113 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_114 : W32.to_sint (twiddle 242) = 2931.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_114 : roots 127 114 = 11109.
proof. by rewrite /roots /decode /= layer7_twiddle_value_114 /=. qed.
lemma layer7_root_spec_114 : roots 127 114 = root_spec 242.
proof. rewrite layer7_root_114 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_115 : W32.to_sint (twiddle 243) = 9217.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_115 : roots 127 115 = 43188.
proof. by rewrite /roots /decode /= layer7_twiddle_value_115 /=. qed.
lemma layer7_root_spec_115 : roots 127 115 = root_spec 243.
proof. rewrite layer7_root_115 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_116 : W32.to_sint (twiddle 244) = -21126.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_116 : roots 127 116 = 9864.
proof. by rewrite /roots /decode /= layer7_twiddle_value_116 /=. qed.
lemma layer7_root_spec_116 : roots 127 116 = root_spec 244.
proof. rewrite layer7_root_116 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_117 : W32.to_sint (twiddle 245) = -14203.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_117 : roots 127 117 = 10351.
proof. by rewrite /roots /decode /= layer7_twiddle_value_117 /=. qed.
lemma layer7_root_spec_117 : roots 127 117 = root_spec 245.
proof. rewrite layer7_root_117 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_118 : W32.to_sint (twiddle 246) = 25492.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_118 : roots 127 118 = 50595.
proof. by rewrite /roots /decode /= layer7_twiddle_value_118 /=. qed.
lemma layer7_root_spec_118 : roots 127 118 = root_spec 246.
proof. rewrite layer7_root_118 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_119 : W32.to_sint (twiddle 247) = -12831.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_119 : roots 127 119 = 46520.
proof. by rewrite /roots /decode /= layer7_twiddle_value_119 /=. qed.
lemma layer7_root_spec_119 : roots 127 119 = root_spec 247.
proof. rewrite layer7_root_119 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_120 : W32.to_sint (twiddle 248) = 7947.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_120 : roots 127 120 = 49864.
proof. by rewrite /roots /decode /= layer7_twiddle_value_120 /=. qed.
lemma layer7_root_spec_120 : roots 127 120 = root_spec 248.
proof. rewrite layer7_root_120 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_121 : W32.to_sint (twiddle 249) = 17463.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_121 : roots 127 121 = 62424.
proof. by rewrite /roots /decode /= layer7_twiddle_value_121 /=. qed.
lemma layer7_root_spec_121 : roots 127 121 = root_spec 249.
proof. rewrite layer7_root_121 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_122 : W32.to_sint (twiddle 250) = -12979.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_122 : roots 127 122 = 8387.
proof. by rewrite /roots /decode /= layer7_twiddle_value_122 /=. qed.
lemma layer7_root_spec_122 : roots 127 122 = root_spec 250.
proof. rewrite layer7_root_122 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_123 : W32.to_sint (twiddle 251) = 29003.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_123 : roots 127 123 = 61195.
proof. by rewrite /roots /decode /= layer7_twiddle_value_123 /=. qed.
lemma layer7_root_spec_123 : roots 127 123 = root_spec 251.
proof. rewrite layer7_root_123 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_124 : W32.to_sint (twiddle 252) = 31612.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_124 : roots 127 124 = 40775.
proof. by rewrite /roots /decode /= layer7_twiddle_value_124 /=. qed.
lemma layer7_root_spec_124 : roots 127 124 = root_spec 252.
proof. rewrite layer7_root_124 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_125 : W32.to_sint (twiddle 253) = 26554.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_125 : roots 127 125 = 14737.
proof. by rewrite /roots /decode /= layer7_twiddle_value_125 /=. qed.
lemma layer7_root_spec_125 : roots 127 125 = root_spec 253.
proof. rewrite layer7_root_125 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_126 : W32.to_sint (twiddle 254) = 8241.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_126 : roots 127 126 = 25358.
proof. by rewrite /roots /decode /= layer7_twiddle_value_126 /=. qed.
lemma layer7_root_spec_126 : roots 127 126 = root_spec 254.
proof. rewrite layer7_root_126 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_127 : W32.to_sint (twiddle 255) = -20175.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_127 : roots 127 127 = 58304.
proof. by rewrite /roots /decode /= layer7_twiddle_value_127 /=. qed.
lemma layer7_root_spec_127 : roots 127 127 = root_spec 255.
proof. rewrite layer7_root_127 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddles : twiddles_valid 127 128.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer7_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer7_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer7_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer7_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer7_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer7_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer7_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer7_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer7_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer7_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer7_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer7_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer7_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer7_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer7_twiddle_value_14 /=.
case (b = 15) => E15.
+ by rewrite E15 /= layer7_twiddle_value_15 /=.
case (b = 16) => E16.
+ by rewrite E16 /= layer7_twiddle_value_16 /=.
case (b = 17) => E17.
+ by rewrite E17 /= layer7_twiddle_value_17 /=.
case (b = 18) => E18.
+ by rewrite E18 /= layer7_twiddle_value_18 /=.
case (b = 19) => E19.
+ by rewrite E19 /= layer7_twiddle_value_19 /=.
case (b = 20) => E20.
+ by rewrite E20 /= layer7_twiddle_value_20 /=.
case (b = 21) => E21.
+ by rewrite E21 /= layer7_twiddle_value_21 /=.
case (b = 22) => E22.
+ by rewrite E22 /= layer7_twiddle_value_22 /=.
case (b = 23) => E23.
+ by rewrite E23 /= layer7_twiddle_value_23 /=.
case (b = 24) => E24.
+ by rewrite E24 /= layer7_twiddle_value_24 /=.
case (b = 25) => E25.
+ by rewrite E25 /= layer7_twiddle_value_25 /=.
case (b = 26) => E26.
+ by rewrite E26 /= layer7_twiddle_value_26 /=.
case (b = 27) => E27.
+ by rewrite E27 /= layer7_twiddle_value_27 /=.
case (b = 28) => E28.
+ by rewrite E28 /= layer7_twiddle_value_28 /=.
case (b = 29) => E29.
+ by rewrite E29 /= layer7_twiddle_value_29 /=.
case (b = 30) => E30.
+ by rewrite E30 /= layer7_twiddle_value_30 /=.
case (b = 31) => E31.
+ by rewrite E31 /= layer7_twiddle_value_31 /=.
case (b = 32) => E32.
+ by rewrite E32 /= layer7_twiddle_value_32 /=.
case (b = 33) => E33.
+ by rewrite E33 /= layer7_twiddle_value_33 /=.
case (b = 34) => E34.
+ by rewrite E34 /= layer7_twiddle_value_34 /=.
case (b = 35) => E35.
+ by rewrite E35 /= layer7_twiddle_value_35 /=.
case (b = 36) => E36.
+ by rewrite E36 /= layer7_twiddle_value_36 /=.
case (b = 37) => E37.
+ by rewrite E37 /= layer7_twiddle_value_37 /=.
case (b = 38) => E38.
+ by rewrite E38 /= layer7_twiddle_value_38 /=.
case (b = 39) => E39.
+ by rewrite E39 /= layer7_twiddle_value_39 /=.
case (b = 40) => E40.
+ by rewrite E40 /= layer7_twiddle_value_40 /=.
case (b = 41) => E41.
+ by rewrite E41 /= layer7_twiddle_value_41 /=.
case (b = 42) => E42.
+ by rewrite E42 /= layer7_twiddle_value_42 /=.
case (b = 43) => E43.
+ by rewrite E43 /= layer7_twiddle_value_43 /=.
case (b = 44) => E44.
+ by rewrite E44 /= layer7_twiddle_value_44 /=.
case (b = 45) => E45.
+ by rewrite E45 /= layer7_twiddle_value_45 /=.
case (b = 46) => E46.
+ by rewrite E46 /= layer7_twiddle_value_46 /=.
case (b = 47) => E47.
+ by rewrite E47 /= layer7_twiddle_value_47 /=.
case (b = 48) => E48.
+ by rewrite E48 /= layer7_twiddle_value_48 /=.
case (b = 49) => E49.
+ by rewrite E49 /= layer7_twiddle_value_49 /=.
case (b = 50) => E50.
+ by rewrite E50 /= layer7_twiddle_value_50 /=.
case (b = 51) => E51.
+ by rewrite E51 /= layer7_twiddle_value_51 /=.
case (b = 52) => E52.
+ by rewrite E52 /= layer7_twiddle_value_52 /=.
case (b = 53) => E53.
+ by rewrite E53 /= layer7_twiddle_value_53 /=.
case (b = 54) => E54.
+ by rewrite E54 /= layer7_twiddle_value_54 /=.
case (b = 55) => E55.
+ by rewrite E55 /= layer7_twiddle_value_55 /=.
case (b = 56) => E56.
+ by rewrite E56 /= layer7_twiddle_value_56 /=.
case (b = 57) => E57.
+ by rewrite E57 /= layer7_twiddle_value_57 /=.
case (b = 58) => E58.
+ by rewrite E58 /= layer7_twiddle_value_58 /=.
case (b = 59) => E59.
+ by rewrite E59 /= layer7_twiddle_value_59 /=.
case (b = 60) => E60.
+ by rewrite E60 /= layer7_twiddle_value_60 /=.
case (b = 61) => E61.
+ by rewrite E61 /= layer7_twiddle_value_61 /=.
case (b = 62) => E62.
+ by rewrite E62 /= layer7_twiddle_value_62 /=.
case (b = 63) => E63.
+ by rewrite E63 /= layer7_twiddle_value_63 /=.
case (b = 64) => E64.
+ by rewrite E64 /= layer7_twiddle_value_64 /=.
case (b = 65) => E65.
+ by rewrite E65 /= layer7_twiddle_value_65 /=.
case (b = 66) => E66.
+ by rewrite E66 /= layer7_twiddle_value_66 /=.
case (b = 67) => E67.
+ by rewrite E67 /= layer7_twiddle_value_67 /=.
case (b = 68) => E68.
+ by rewrite E68 /= layer7_twiddle_value_68 /=.
case (b = 69) => E69.
+ by rewrite E69 /= layer7_twiddle_value_69 /=.
case (b = 70) => E70.
+ by rewrite E70 /= layer7_twiddle_value_70 /=.
case (b = 71) => E71.
+ by rewrite E71 /= layer7_twiddle_value_71 /=.
case (b = 72) => E72.
+ by rewrite E72 /= layer7_twiddle_value_72 /=.
case (b = 73) => E73.
+ by rewrite E73 /= layer7_twiddle_value_73 /=.
case (b = 74) => E74.
+ by rewrite E74 /= layer7_twiddle_value_74 /=.
case (b = 75) => E75.
+ by rewrite E75 /= layer7_twiddle_value_75 /=.
case (b = 76) => E76.
+ by rewrite E76 /= layer7_twiddle_value_76 /=.
case (b = 77) => E77.
+ by rewrite E77 /= layer7_twiddle_value_77 /=.
case (b = 78) => E78.
+ by rewrite E78 /= layer7_twiddle_value_78 /=.
case (b = 79) => E79.
+ by rewrite E79 /= layer7_twiddle_value_79 /=.
case (b = 80) => E80.
+ by rewrite E80 /= layer7_twiddle_value_80 /=.
case (b = 81) => E81.
+ by rewrite E81 /= layer7_twiddle_value_81 /=.
case (b = 82) => E82.
+ by rewrite E82 /= layer7_twiddle_value_82 /=.
case (b = 83) => E83.
+ by rewrite E83 /= layer7_twiddle_value_83 /=.
case (b = 84) => E84.
+ by rewrite E84 /= layer7_twiddle_value_84 /=.
case (b = 85) => E85.
+ by rewrite E85 /= layer7_twiddle_value_85 /=.
case (b = 86) => E86.
+ by rewrite E86 /= layer7_twiddle_value_86 /=.
case (b = 87) => E87.
+ by rewrite E87 /= layer7_twiddle_value_87 /=.
case (b = 88) => E88.
+ by rewrite E88 /= layer7_twiddle_value_88 /=.
case (b = 89) => E89.
+ by rewrite E89 /= layer7_twiddle_value_89 /=.
case (b = 90) => E90.
+ by rewrite E90 /= layer7_twiddle_value_90 /=.
case (b = 91) => E91.
+ by rewrite E91 /= layer7_twiddle_value_91 /=.
case (b = 92) => E92.
+ by rewrite E92 /= layer7_twiddle_value_92 /=.
case (b = 93) => E93.
+ by rewrite E93 /= layer7_twiddle_value_93 /=.
case (b = 94) => E94.
+ by rewrite E94 /= layer7_twiddle_value_94 /=.
case (b = 95) => E95.
+ by rewrite E95 /= layer7_twiddle_value_95 /=.
case (b = 96) => E96.
+ by rewrite E96 /= layer7_twiddle_value_96 /=.
case (b = 97) => E97.
+ by rewrite E97 /= layer7_twiddle_value_97 /=.
case (b = 98) => E98.
+ by rewrite E98 /= layer7_twiddle_value_98 /=.
case (b = 99) => E99.
+ by rewrite E99 /= layer7_twiddle_value_99 /=.
case (b = 100) => E100.
+ by rewrite E100 /= layer7_twiddle_value_100 /=.
case (b = 101) => E101.
+ by rewrite E101 /= layer7_twiddle_value_101 /=.
case (b = 102) => E102.
+ by rewrite E102 /= layer7_twiddle_value_102 /=.
case (b = 103) => E103.
+ by rewrite E103 /= layer7_twiddle_value_103 /=.
case (b = 104) => E104.
+ by rewrite E104 /= layer7_twiddle_value_104 /=.
case (b = 105) => E105.
+ by rewrite E105 /= layer7_twiddle_value_105 /=.
case (b = 106) => E106.
+ by rewrite E106 /= layer7_twiddle_value_106 /=.
case (b = 107) => E107.
+ by rewrite E107 /= layer7_twiddle_value_107 /=.
case (b = 108) => E108.
+ by rewrite E108 /= layer7_twiddle_value_108 /=.
case (b = 109) => E109.
+ by rewrite E109 /= layer7_twiddle_value_109 /=.
case (b = 110) => E110.
+ by rewrite E110 /= layer7_twiddle_value_110 /=.
case (b = 111) => E111.
+ by rewrite E111 /= layer7_twiddle_value_111 /=.
case (b = 112) => E112.
+ by rewrite E112 /= layer7_twiddle_value_112 /=.
case (b = 113) => E113.
+ by rewrite E113 /= layer7_twiddle_value_113 /=.
case (b = 114) => E114.
+ by rewrite E114 /= layer7_twiddle_value_114 /=.
case (b = 115) => E115.
+ by rewrite E115 /= layer7_twiddle_value_115 /=.
case (b = 116) => E116.
+ by rewrite E116 /= layer7_twiddle_value_116 /=.
case (b = 117) => E117.
+ by rewrite E117 /= layer7_twiddle_value_117 /=.
case (b = 118) => E118.
+ by rewrite E118 /= layer7_twiddle_value_118 /=.
case (b = 119) => E119.
+ by rewrite E119 /= layer7_twiddle_value_119 /=.
case (b = 120) => E120.
+ by rewrite E120 /= layer7_twiddle_value_120 /=.
case (b = 121) => E121.
+ by rewrite E121 /= layer7_twiddle_value_121 /=.
case (b = 122) => E122.
+ by rewrite E122 /= layer7_twiddle_value_122 /=.
case (b = 123) => E123.
+ by rewrite E123 /= layer7_twiddle_value_123 /=.
case (b = 124) => E124.
+ by rewrite E124 /= layer7_twiddle_value_124 /=.
case (b = 125) => E125.
+ by rewrite E125 /= layer7_twiddle_value_125 /=.
case (b = 126) => E126.
+ by rewrite E126 /= layer7_twiddle_value_126 /=.
have -> : b = 127 by smt().
by rewrite /= layer7_twiddle_value_127 /=.
qed.

lemma layer7_layer_functional (ap : BArray1024.t) :
  Layer7.input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=1 /\ zetasctr=127 ==>
    Layer7.Shared.stage ap res.`1 1 128 (HAETAELayer.roots 127) /\
    Layer7.output_bound res.`1 /\ res.`2=255 /\ res.`3=0].
proof.
move=> Hi.
have H := Layer7.layer_functional ap 1 128 127
  layer7_admissible _ _ _ _ layer7_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer7_layer_call (ap : BArray1024.t) :
  hoare [HAETAELayerView.layer :
    rp=ap /\ len=1 /\ zetasctr=127 /\ Layer7.input_bound ap ==>
    Layer7.Shared.stage ap res.`1 1 128 (HAETAELayer.roots 127) /\
    Layer7.output_bound res.`1 /\ res.`2=255 /\ res.`3=0].
proof.
case (Layer7.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer7_layer_functional ap Hi) => /#.
qed.
lemma layer7_layer_total (ap : BArray1024.t) :
  Layer7.input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=1 /\ zetasctr=127 ==>
    Layer7.Shared.stage ap res.`1 1 128 (HAETAELayer.roots 127) /\
    Layer7.output_bound res.`1 /\ res.`2=255 /\ res.`3=0] = 1%r.
proof.
move=> Hi.
have H := Layer7.layer_total ap 1 128 127
  layer7_admissible _ _ _ _ layer7_twiddles Hi; first 4 done.
exact H.
qed.
