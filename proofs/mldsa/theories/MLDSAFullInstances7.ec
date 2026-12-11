(* Generated scalar instance 7; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer7 with
  op input_limit <- 67051527,
  op output_limit <- 75431944.
lemma layer7_admissible : Layer7.admissible.
proof. by rewrite /Layer7.admissible /=. qed.

lemma layer7_twiddle_value_0 : W32.to_sint (twiddle 127) = 2091667.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_0 : roots (126) 0 = 1753.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_0 /=. qed.
lemma layer7_root_spec_0 : roots (126) 0 = root_spec 128.
proof. rewrite layer7_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_1 : W32.to_sint (twiddle 128) = 3407706.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_1 : roots (126) 1 = 6444997.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_1 /=. qed.
lemma layer7_root_spec_1 : roots (126) 1 = root_spec 129.
proof. rewrite layer7_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_2 : W32.to_sint (twiddle 129) = 2316500.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_2 : roots (126) 2 = 5720892.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_2 /=. qed.
lemma layer7_root_spec_2 : roots (126) 2 = root_spec 130.
proof. rewrite layer7_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_3 : W32.to_sint (twiddle 130) = 3817976.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_3 : roots (126) 3 = 6924527.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_3 /=. qed.
lemma layer7_root_spec_3 : roots (126) 3 = root_spec 131.
proof. rewrite layer7_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_4 : W32.to_sint (twiddle 131) = -3342478.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_4 : roots (126) 4 = 2660408.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_4 /=. qed.
lemma layer7_root_spec_4 : roots (126) 4 = root_spec 132.
proof. rewrite layer7_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_5 : W32.to_sint (twiddle 132) = 2244091.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_5 : roots (126) 5 = 6600190.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_5 /=. qed.
lemma layer7_root_spec_5 : roots (126) 5 = root_spec 133.
proof. rewrite layer7_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_6 : W32.to_sint (twiddle 133) = -2446433.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_6 : roots (126) 6 = 8321269.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_6 /=. qed.
lemma layer7_root_spec_6 : roots (126) 6 = root_spec 134.
proof. rewrite layer7_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_7 : W32.to_sint (twiddle 134) = -3562462.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_7 : roots (126) 7 = 2772600.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_7 /=. qed.
lemma layer7_root_spec_7 : roots (126) 7 = root_spec 135.
proof. rewrite layer7_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_8 : W32.to_sint (twiddle 135) = 266997.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_8 : roots (126) 8 = 1182243.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_8 /=. qed.
lemma layer7_root_spec_8 : roots (126) 8 = root_spec 136.
proof. rewrite layer7_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_9 : W32.to_sint (twiddle 136) = 2434439.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_9 : roots (126) 9 = 87208.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_9 /=. qed.
lemma layer7_root_spec_9 : roots (126) 9 = root_spec 137.
proof. rewrite layer7_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_10 : W32.to_sint (twiddle 137) = -1235728.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_10 : roots (126) 10 = 636927.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_10 /=. qed.
lemma layer7_root_spec_10 : roots (126) 10 = root_spec 138.
proof. rewrite layer7_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_11 : W32.to_sint (twiddle 138) = 3513181.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_11 : roots (126) 11 = 4415111.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_11 /=. qed.
lemma layer7_root_spec_11 : roots (126) 11 = root_spec 139.
proof. rewrite layer7_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_12 : W32.to_sint (twiddle 139) = -3520352.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_12 : roots (126) 12 = 4423672.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_12 /=. qed.
lemma layer7_root_spec_12 : roots (126) 12 = root_spec 140.
proof. rewrite layer7_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_13 : W32.to_sint (twiddle 140) = -3759364.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_13 : roots (126) 13 = 6084020.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_13 /=. qed.
lemma layer7_root_spec_13 : roots (126) 13 = root_spec 141.
proof. rewrite layer7_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_14 : W32.to_sint (twiddle 141) = -1197226.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_14 : roots (126) 14 = 5095502.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_14 /=. qed.
lemma layer7_root_spec_14 : roots (126) 14 = root_spec 142.
proof. rewrite layer7_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_15 : W32.to_sint (twiddle 142) = -3193378.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_15 : roots (126) 15 = 4663471.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_15 /=. qed.
lemma layer7_root_spec_15 : roots (126) 15 = root_spec 143.
proof. rewrite layer7_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_16 : W32.to_sint (twiddle 143) = 900702.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_16 : roots (126) 16 = 8352605.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_16 /=. qed.
lemma layer7_root_spec_16 : roots (126) 16 = root_spec 144.
proof. rewrite layer7_root_16 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_17 : W32.to_sint (twiddle 144) = 1859098.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_17 : roots (126) 17 = 822541.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_17 /=. qed.
lemma layer7_root_spec_17 : roots (126) 17 = root_spec 145.
proof. rewrite layer7_root_17 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_18 : W32.to_sint (twiddle 145) = 909542.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_18 : roots (126) 18 = 1009365.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_18 /=. qed.
lemma layer7_root_spec_18 : roots (126) 18 = root_spec 146.
proof. rewrite layer7_root_18 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_19 : W32.to_sint (twiddle 146) = 819034.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_19 : roots (126) 19 = 5926272.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_19 /=. qed.
lemma layer7_root_spec_19 : roots (126) 19 = root_spec 147.
proof. rewrite layer7_root_19 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_20 : W32.to_sint (twiddle 147) = 495491.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_20 : roots (126) 20 = 6400920.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_20 /=. qed.
lemma layer7_root_spec_20 : roots (126) 20 = root_spec 148.
proof. rewrite layer7_root_20 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_21 : W32.to_sint (twiddle 148) = -1613174.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_21 : roots (126) 21 = 1596822.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_21 /=. qed.
lemma layer7_root_spec_21 : roots (126) 21 = root_spec 149.
proof. rewrite layer7_root_21 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_22 : W32.to_sint (twiddle 149) = -43260.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_22 : roots (126) 22 = 4423473.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_22 /=. qed.
lemma layer7_root_spec_22 : roots (126) 22 = root_spec 150.
proof. rewrite layer7_root_22 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_23 : W32.to_sint (twiddle 150) = -522500.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_23 : roots (126) 23 = 4620952.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_23 /=. qed.
lemma layer7_root_spec_23 : roots (126) 23 = root_spec 151.
proof. rewrite layer7_root_23 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_24 : W32.to_sint (twiddle 151) = -655327.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_24 : roots (126) 24 = 6695264.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_24 /=. qed.
lemma layer7_root_spec_24 : roots (126) 24 = root_spec 152.
proof. rewrite layer7_root_24 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_25 : W32.to_sint (twiddle 152) = -3122442.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_25 : roots (126) 25 = 4969849.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_25 /=. qed.
lemma layer7_root_spec_25 : roots (126) 25 = root_spec 153.
proof. rewrite layer7_root_25 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_26 : W32.to_sint (twiddle 153) = 2031748.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_26 : roots (126) 26 = 2678278.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_26 /=. qed.
lemma layer7_root_spec_26 : roots (126) 26 = root_spec 154.
proof. rewrite layer7_root_26 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_27 : W32.to_sint (twiddle 154) = 3207046.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_27 : roots (126) 27 = 4611469.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_27 /=. qed.
lemma layer7_root_spec_27 : roots (126) 27 = root_spec 155.
proof. rewrite layer7_root_27 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_28 : W32.to_sint (twiddle 155) = -3556995.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_28 : roots (126) 28 = 4829411.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_28 /=. qed.
lemma layer7_root_spec_28 : roots (126) 28 = root_spec 156.
proof. rewrite layer7_root_28 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_29 : W32.to_sint (twiddle 156) = -525098.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_29 : roots (126) 29 = 635956.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_29 /=. qed.
lemma layer7_root_spec_29 : roots (126) 29 = root_spec 157.
proof. rewrite layer7_root_29 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_30 : W32.to_sint (twiddle 157) = -768622.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_30 : roots (126) 30 = 8129971.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_30 /=. qed.
lemma layer7_root_spec_30 : roots (126) 30 = root_spec 158.
proof. rewrite layer7_root_30 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_31 : W32.to_sint (twiddle 158) = -3595838.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_31 : roots (126) 31 = 5925040.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_31 /=. qed.
lemma layer7_root_spec_31 : roots (126) 31 = root_spec 159.
proof. rewrite layer7_root_31 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_32 : W32.to_sint (twiddle 159) = 342297.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_32 : roots (126) 32 = 4234153.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_32 /=. qed.
lemma layer7_root_spec_32 : roots (126) 32 = root_spec 160.
proof. rewrite layer7_root_32 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_33 : W32.to_sint (twiddle 160) = 286988.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_33 : roots (126) 33 = 6607829.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_33 /=. qed.
lemma layer7_root_spec_33 : roots (126) 33 = root_spec 161.
proof. rewrite layer7_root_33 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_34 : W32.to_sint (twiddle 161) = -2437823.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_34 : roots (126) 34 = 2192938.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_34 /=. qed.
lemma layer7_root_spec_34 : roots (126) 34 = root_spec 162.
proof. rewrite layer7_root_34 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_35 : W32.to_sint (twiddle 162) = 4108315.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_35 : roots (126) 35 = 6653329.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_35 /=. qed.
lemma layer7_root_spec_35 : roots (126) 35 = root_spec 163.
proof. rewrite layer7_root_35 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_36 : W32.to_sint (twiddle 163) = 3437287.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_36 : roots (126) 36 = 2387513.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_36 /=. qed.
lemma layer7_root_spec_36 : roots (126) 36 = root_spec 164.
proof. rewrite layer7_root_36 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_37 : W32.to_sint (twiddle 164) = -3342277.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_37 : roots (126) 37 = 4768667.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_37 /=. qed.
lemma layer7_root_spec_37 : roots (126) 37 = root_spec 165.
proof. rewrite layer7_root_37 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_38 : W32.to_sint (twiddle 165) = 1735879.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_38 : roots (126) 38 = 8111961.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_38 /=. qed.
lemma layer7_root_spec_38 : roots (126) 38 = root_spec 166.
proof. rewrite layer7_root_38 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_39 : W32.to_sint (twiddle 166) = 203044.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_39 : roots (126) 39 = 5199961.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_39 /=. qed.
lemma layer7_root_spec_39 : roots (126) 39 = root_spec 167.
proof. rewrite layer7_root_39 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_40 : W32.to_sint (twiddle 167) = 2842341.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_40 : roots (126) 40 = 3747250.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_40 /=. qed.
lemma layer7_root_spec_40 : roots (126) 40 = root_spec 168.
proof. rewrite layer7_root_40 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_41 : W32.to_sint (twiddle 168) = 2691481.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_41 : roots (126) 41 = 2296099.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_41 /=. qed.
lemma layer7_root_spec_41 : roots (126) 41 = root_spec 169.
proof. rewrite layer7_root_41 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_42 : W32.to_sint (twiddle 169) = -2590150.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_42 : roots (126) 42 = 1239911.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_42 /=. qed.
lemma layer7_root_spec_42 : roots (126) 42 = root_spec 170.
proof. rewrite layer7_root_42 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_43 : W32.to_sint (twiddle 170) = 1265009.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_43 : roots (126) 43 = 4541938.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_43 /=. qed.
lemma layer7_root_spec_43 : roots (126) 43 = root_spec 171.
proof. rewrite layer7_root_43 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_44 : W32.to_sint (twiddle 171) = 4055324.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_44 : roots (126) 44 = 3195676.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_44 /=. qed.
lemma layer7_root_spec_44 : roots (126) 44 = root_spec 172.
proof. rewrite layer7_root_44 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_45 : W32.to_sint (twiddle 172) = 1247620.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_45 : roots (126) 45 = 2642980.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_45 /=. qed.
lemma layer7_root_spec_45 : roots (126) 45 = root_spec 173.
proof. rewrite layer7_root_45 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_46 : W32.to_sint (twiddle 173) = 2486353.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_46 : roots (126) 46 = 1254190.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_46 /=. qed.
lemma layer7_root_spec_46 : roots (126) 46 = root_spec 174.
proof. rewrite layer7_root_46 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_47 : W32.to_sint (twiddle 174) = 1595974.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_47 : roots (126) 47 = 8368000.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_47 /=. qed.
lemma layer7_root_spec_47 : roots (126) 47 = root_spec 175.
proof. rewrite layer7_root_47 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_48 : W32.to_sint (twiddle 175) = -3767016.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_48 : roots (126) 48 = 2998219.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_48 /=. qed.
lemma layer7_root_spec_48 : roots (126) 48 = root_spec 176.
proof. rewrite layer7_root_48 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_49 : W32.to_sint (twiddle 176) = 1250494.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_49 : roots (126) 49 = 141835.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_49 /=. qed.
lemma layer7_root_spec_49 : roots (126) 49 = root_spec 177.
proof. rewrite layer7_root_49 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_50 : W32.to_sint (twiddle 177) = 2635921.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_50 : roots (126) 50 = 8291116.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_50 /=. qed.
lemma layer7_root_spec_50 : roots (126) 50 = root_spec 178.
proof. rewrite layer7_root_50 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_51 : W32.to_sint (twiddle 178) = -3548272.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_51 : roots (126) 51 = 2513018.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_51 /=. qed.
lemma layer7_root_spec_51 : roots (126) 51 = root_spec 179.
proof. rewrite layer7_root_51 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_52 : W32.to_sint (twiddle 179) = -2994039.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_52 : roots (126) 52 = 7025525.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_52 /=. qed.
lemma layer7_root_spec_52 : roots (126) 52 = root_spec 180.
proof. rewrite layer7_root_52 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_53 : W32.to_sint (twiddle 180) = 1869119.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_53 : roots (126) 53 = 613238.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_53 /=. qed.
lemma layer7_root_spec_53 : roots (126) 53 = root_spec 181.
proof. rewrite layer7_root_53 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_54 : W32.to_sint (twiddle 181) = 1903435.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_54 : roots (126) 54 = 7070156.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_54 /=. qed.
lemma layer7_root_spec_54 : roots (126) 54 = root_spec 182.
proof. rewrite layer7_root_54 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_55 : W32.to_sint (twiddle 182) = -1050970.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_55 : roots (126) 55 = 6161950.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_55 /=. qed.
lemma layer7_root_spec_55 : roots (126) 55 = root_spec 183.
proof. rewrite layer7_root_55 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_56 : W32.to_sint (twiddle 183) = -1333058.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_56 : roots (126) 56 = 7921677.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_56 /=. qed.
lemma layer7_root_spec_56 : roots (126) 56 = root_spec 184.
proof. rewrite layer7_root_56 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_57 : W32.to_sint (twiddle 184) = 1237275.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_57 : roots (126) 57 = 6458423.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_57 /=. qed.
lemma layer7_root_spec_57 : roots (126) 57 = root_spec 185.
proof. rewrite layer7_root_57 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_58 : W32.to_sint (twiddle 185) = -3318210.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_58 : roots (126) 58 = 4040196.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_58 /=. qed.
lemma layer7_root_spec_58 : roots (126) 58 = root_spec 186.
proof. rewrite layer7_root_58 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_59 : W32.to_sint (twiddle 186) = -1430225.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_59 : roots (126) 59 = 4908348.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_59 /=. qed.
lemma layer7_root_spec_59 : roots (126) 59 = root_spec 187.
proof. rewrite layer7_root_59 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_60 : W32.to_sint (twiddle 187) = -451100.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_60 : roots (126) 60 = 2039144.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_60 /=. qed.
lemma layer7_root_spec_60 : roots (126) 60 = root_spec 188.
proof. rewrite layer7_root_60 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_61 : W32.to_sint (twiddle 188) = 1312455.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_61 : roots (126) 61 = 6500539.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_61 /=. qed.
lemma layer7_root_spec_61 : roots (126) 61 = root_spec 189.
proof. rewrite layer7_root_61 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_62 : W32.to_sint (twiddle 189) = 3306115.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_62 : roots (126) 62 = 7561656.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_62 /=. qed.
lemma layer7_root_spec_62 : roots (126) 62 = root_spec 190.
proof. rewrite layer7_root_62 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_63 : W32.to_sint (twiddle 190) = -1962642.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_63 : roots (126) 63 = 6201452.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_63 /=. qed.
lemma layer7_root_spec_63 : roots (126) 63 = root_spec 191.
proof. rewrite layer7_root_63 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_64 : W32.to_sint (twiddle 191) = -1279661.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_64 : roots (126) 64 = 6757063.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_64 /=. qed.
lemma layer7_root_spec_64 : roots (126) 64 = root_spec 192.
proof. rewrite layer7_root_64 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_65 : W32.to_sint (twiddle 192) = 1917081.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_65 : roots (126) 65 = 2105286.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_65 /=. qed.
lemma layer7_root_spec_65 : roots (126) 65 = root_spec 193.
proof. rewrite layer7_root_65 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_66 : W32.to_sint (twiddle 193) = -2546312.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_66 : roots (126) 66 = 6006015.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_66 /=. qed.
lemma layer7_root_spec_66 : roots (126) 66 = root_spec 194.
proof. rewrite layer7_root_66 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_67 : W32.to_sint (twiddle 194) = -1374803.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_67 : roots (126) 67 = 6346610.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_67 /=. qed.
lemma layer7_root_spec_67 : roots (126) 67 = root_spec 195.
proof. rewrite layer7_root_67 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_68 : W32.to_sint (twiddle 195) = 1500165.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_68 : roots (126) 68 = 586241.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_68 /=. qed.
lemma layer7_root_spec_68 : roots (126) 68 = root_spec 196.
proof. rewrite layer7_root_68 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_69 : W32.to_sint (twiddle 196) = 777191.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_69 : roots (126) 69 = 7200804.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_69 /=. qed.
lemma layer7_root_spec_69 : roots (126) 69 = root_spec 197.
proof. rewrite layer7_root_69 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_70 : W32.to_sint (twiddle 197) = 2235880.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_70 : roots (126) 70 = 527981.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_70 /=. qed.
lemma layer7_root_spec_70 : roots (126) 70 = root_spec 198.
proof. rewrite layer7_root_70 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_71 : W32.to_sint (twiddle 198) = 3406031.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_71 : roots (126) 71 = 5637006.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_71 /=. qed.
lemma layer7_root_spec_71 : roots (126) 71 = root_spec 199.
proof. rewrite layer7_root_71 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_72 : W32.to_sint (twiddle 199) = -542412.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_72 : roots (126) 72 = 6903432.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_72 /=. qed.
lemma layer7_root_spec_72 : roots (126) 72 = root_spec 200.
proof. rewrite layer7_root_72 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_73 : W32.to_sint (twiddle 200) = -2831860.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_73 : roots (126) 73 = 1994046.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_73 /=. qed.
lemma layer7_root_spec_73 : roots (126) 73 = root_spec 201.
proof. rewrite layer7_root_73 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_74 : W32.to_sint (twiddle 201) = -1671176.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_74 : roots (126) 74 = 2491325.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_74 /=. qed.
lemma layer7_root_spec_74 : roots (126) 74 = root_spec 202.
proof. rewrite layer7_root_74 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_75 : W32.to_sint (twiddle 202) = -1846953.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_75 : roots (126) 75 = 6987258.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_75 /=. qed.
lemma layer7_root_spec_75 : roots (126) 75 = root_spec 203.
proof. rewrite layer7_root_75 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_76 : W32.to_sint (twiddle 203) = -2584293.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_76 : roots (126) 76 = 507927.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_76 /=. qed.
lemma layer7_root_spec_76 : roots (126) 76 = root_spec 204.
proof. rewrite layer7_root_76 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_77 : W32.to_sint (twiddle 204) = -3724270.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_77 : roots (126) 77 = 7192532.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_77 /=. qed.
lemma layer7_root_spec_77 : roots (126) 77 = root_spec 205.
proof. rewrite layer7_root_77 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_78 : W32.to_sint (twiddle 205) = 594136.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_78 : roots (126) 78 = 7655613.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_78 /=. qed.
lemma layer7_root_spec_78 : roots (126) 78 = root_spec 206.
proof. rewrite layer7_root_78 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_79 : W32.to_sint (twiddle 206) = -3776993.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_79 : roots (126) 79 = 6545891.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_79 /=. qed.
lemma layer7_root_spec_79 : roots (126) 79 = root_spec 207.
proof. rewrite layer7_root_79 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_80 : W32.to_sint (twiddle 207) = -2013608.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_80 : roots (126) 80 = 5346675.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_80 /=. qed.
lemma layer7_root_spec_80 : roots (126) 80 = root_spec 208.
proof. rewrite layer7_root_80 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_81 : W32.to_sint (twiddle 208) = 2432395.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_81 : roots (126) 81 = 8041997.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_81 /=. qed.
lemma layer7_root_spec_81 : roots (126) 81 = root_spec 209.
proof. rewrite layer7_root_81 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_82 : W32.to_sint (twiddle 209) = 2454455.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_82 : roots (126) 82 = 2647994.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_82 /=. qed.
lemma layer7_root_spec_82 : roots (126) 82 = root_spec 210.
proof. rewrite layer7_root_82 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_83 : W32.to_sint (twiddle 210) = -164721.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_83 : roots (126) 83 = 3009748.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_83 /=. qed.
lemma layer7_root_spec_83 : roots (126) 83 = root_spec 211.
proof. rewrite layer7_root_83 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_84 : W32.to_sint (twiddle 211) = 1957272.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_84 : roots (126) 84 = 5767564.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_84 /=. qed.
lemma layer7_root_spec_84 : roots (126) 84 = root_spec 212.
proof. rewrite layer7_root_84 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_85 : W32.to_sint (twiddle 212) = 3369112.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_85 : roots (126) 85 = 4148469.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_85 /=. qed.
lemma layer7_root_spec_85 : roots (126) 85 = root_spec 213.
proof. rewrite layer7_root_85 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_86 : W32.to_sint (twiddle 213) = 185531.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_86 : roots (126) 86 = 749577.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_86 /=. qed.
lemma layer7_root_spec_86 : roots (126) 86 = root_spec 214.
proof. rewrite layer7_root_86 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_87 : W32.to_sint (twiddle 214) = -1207385.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_87 : roots (126) 87 = 4357667.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_87 /=. qed.
lemma layer7_root_spec_87 : roots (126) 87 = root_spec 215.
proof. rewrite layer7_root_87 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_88 : W32.to_sint (twiddle 215) = -3183426.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_88 : roots (126) 88 = 3980599.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_88 /=. qed.
lemma layer7_root_spec_88 : roots (126) 88 = root_spec 216.
proof. rewrite layer7_root_88 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_89 : W32.to_sint (twiddle 216) = 162844.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_89 : roots (126) 89 = 2569011.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_89 /=. qed.
lemma layer7_root_spec_89 : roots (126) 89 = root_spec 217.
proof. rewrite layer7_root_89 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_90 : W32.to_sint (twiddle 217) = 1616392.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_90 : roots (126) 90 = 6764887.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_90 /=. qed.
lemma layer7_root_spec_90 : roots (126) 90 = root_spec 218.
proof. rewrite layer7_root_90 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_91 : W32.to_sint (twiddle 218) = 3014001.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_91 : roots (126) 91 = 1723229.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_91 /=. qed.
lemma layer7_root_spec_91 : roots (126) 91 = root_spec 219.
proof. rewrite layer7_root_91 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_92 : W32.to_sint (twiddle 219) = 810149.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_92 : roots (126) 92 = 1665318.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_92 /=. qed.
lemma layer7_root_spec_92 : roots (126) 92 = root_spec 220.
proof. rewrite layer7_root_92 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_93 : W32.to_sint (twiddle 220) = 1652634.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_93 : roots (126) 93 = 2028038.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_93 /=. qed.
lemma layer7_root_spec_93 : roots (126) 93 = root_spec 221.
proof. rewrite layer7_root_93 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_94 : W32.to_sint (twiddle 221) = -3694233.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_94 : roots (126) 94 = 1163598.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_94 /=. qed.
lemma layer7_root_spec_94 : roots (126) 94 = root_spec 222.
proof. rewrite layer7_root_94 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_95 : W32.to_sint (twiddle 222) = -1799107.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_95 : roots (126) 95 = 5011144.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_95 /=. qed.
lemma layer7_root_spec_95 : roots (126) 95 = root_spec 223.
proof. rewrite layer7_root_95 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_96 : W32.to_sint (twiddle 223) = -3038916.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_96 : roots (126) 96 = 3994671.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_96 /=. qed.
lemma layer7_root_spec_96 : roots (126) 96 = root_spec 224.
proof. rewrite layer7_root_96 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_97 : W32.to_sint (twiddle 224) = 3523897.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_97 : roots (126) 97 = 8368538.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_97 /=. qed.
lemma layer7_root_spec_97 : roots (126) 97 = root_spec 225.
proof. rewrite layer7_root_97 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_98 : W32.to_sint (twiddle 225) = 3866901.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_98 : roots (126) 98 = 7009900.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_98 /=. qed.
lemma layer7_root_spec_98 : roots (126) 98 = root_spec 226.
proof. rewrite layer7_root_98 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_99 : W32.to_sint (twiddle 226) = 269760.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_99 : roots (126) 99 = 3020393.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_99 /=. qed.
lemma layer7_root_spec_99 : roots (126) 99 = root_spec 227.
proof. rewrite layer7_root_99 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_100 : W32.to_sint (twiddle 227) = 2213111.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_100 : roots (126) 100 = 3363542.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_100 /=. qed.
lemma layer7_root_spec_100 : roots (126) 100 = root_spec 228.
proof. rewrite layer7_root_100 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_101 : W32.to_sint (twiddle 228) = -975884.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_101 : roots (126) 101 = 214880.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_101 /=. qed.
lemma layer7_root_spec_101 : roots (126) 101 = root_spec 229.
proof. rewrite layer7_root_101 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_102 : W32.to_sint (twiddle 229) = 1717735.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_102 : roots (126) 102 = 545376.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_102 /=. qed.
lemma layer7_root_spec_102 : roots (126) 102 = root_spec 230.
proof. rewrite layer7_root_102 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_103 : W32.to_sint (twiddle 230) = 472078.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_103 : roots (126) 103 = 7609976.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_103 /=. qed.
lemma layer7_root_spec_103 : roots (126) 103 = root_spec 231.
proof. rewrite layer7_root_103 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_104 : W32.to_sint (twiddle 231) = -426683.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_104 : roots (126) 104 = 3105558.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_104 /=. qed.
lemma layer7_root_spec_104 : roots (126) 104 = root_spec 232.
proof. rewrite layer7_root_104 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_105 : W32.to_sint (twiddle 232) = 1723600.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_105 : roots (126) 105 = 7277073.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_105 /=. qed.
lemma layer7_root_spec_105 : roots (126) 105 = root_spec 233.
proof. rewrite layer7_root_105 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_106 : W32.to_sint (twiddle 233) = -1803090.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_106 : roots (126) 106 = 508145.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_106 /=. qed.
lemma layer7_root_spec_106 : roots (126) 106 = root_spec 234.
proof. rewrite layer7_root_106 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_107 : W32.to_sint (twiddle 234) = 1910376.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_107 : roots (126) 107 = 7826699.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_107 /=. qed.
lemma layer7_root_spec_107 : roots (126) 107 = root_spec 235.
proof. rewrite layer7_root_107 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_108 : W32.to_sint (twiddle 235) = -1667432.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_108 : roots (126) 108 = 860144.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_108 /=. qed.
lemma layer7_root_spec_108 : roots (126) 108 = root_spec 236.
proof. rewrite layer7_root_108 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_109 : W32.to_sint (twiddle 236) = -1104333.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_109 : roots (126) 109 = 3430436.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_109 /=. qed.
lemma layer7_root_spec_109 : roots (126) 109 = root_spec 237.
proof. rewrite layer7_root_109 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_110 : W32.to_sint (twiddle 237) = -260646.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_110 : roots (126) 110 = 140244.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_110 /=. qed.
lemma layer7_root_spec_110 : roots (126) 110 = root_spec 238.
proof. rewrite layer7_root_110 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_111 : W32.to_sint (twiddle 238) = -3833893.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_111 : roots (126) 111 = 6866265.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_111 /=. qed.
lemma layer7_root_spec_111 : roots (126) 111 = root_spec 239.
proof. rewrite layer7_root_111 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_112 : W32.to_sint (twiddle 239) = -2939036.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_112 : roots (126) 112 = 6195333.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_112 /=. qed.
lemma layer7_root_spec_112 : roots (126) 112 = root_spec 240.
proof. rewrite layer7_root_112 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_113 : W32.to_sint (twiddle 240) = -2235985.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_113 : roots (126) 113 = 3123762.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_113 /=. qed.
lemma layer7_root_spec_113 : roots (126) 113 = root_spec 241.
proof. rewrite layer7_root_113 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_114 : W32.to_sint (twiddle 241) = -420899.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_114 : roots (126) 114 = 2358373.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_114 /=. qed.
lemma layer7_root_spec_114 : roots (126) 114 = root_spec 242.
proof. rewrite layer7_root_114 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_115 : W32.to_sint (twiddle 242) = -2286327.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_115 : roots (126) 115 = 6187330.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_115 /=. qed.
lemma layer7_root_spec_115 : roots (126) 115 = root_spec 243.
proof. rewrite layer7_root_115 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_116 : W32.to_sint (twiddle 243) = 183443.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_116 : roots (126) 116 = 5365997.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_116 /=. qed.
lemma layer7_root_spec_116 : roots (126) 116 = root_spec 244.
proof. rewrite layer7_root_116 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_117 : W32.to_sint (twiddle 244) = -976891.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_117 : roots (126) 117 = 6663603.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_117 /=. qed.
lemma layer7_root_spec_117 : roots (126) 117 = root_spec 245.
proof. rewrite layer7_root_117 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_118 : W32.to_sint (twiddle 245) = 1612842.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_118 : roots (126) 118 = 2926054.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_118 /=. qed.
lemma layer7_root_spec_118 : roots (126) 118 = root_spec 246.
proof. rewrite layer7_root_118 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_119 : W32.to_sint (twiddle 246) = -3545687.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_119 : roots (126) 119 = 7987710.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_119 /=. qed.
lemma layer7_root_spec_119 : roots (126) 119 = root_spec 247.
proof. rewrite layer7_root_119 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_120 : W32.to_sint (twiddle 247) = -554416.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_120 : roots (126) 120 = 8077412.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_120 /=. qed.
lemma layer7_root_spec_120 : roots (126) 120 = root_spec 248.
proof. rewrite layer7_root_120 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_121 : W32.to_sint (twiddle 248) = 3919660.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_121 : roots (126) 121 = 3531229.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_121 /=. qed.
lemma layer7_root_spec_121 : roots (126) 121 = root_spec 249.
proof. rewrite layer7_root_121 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_122 : W32.to_sint (twiddle 249) = -48306.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_122 : roots (126) 122 = 4405932.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_122 /=. qed.
lemma layer7_root_spec_122 : roots (126) 122 = root_spec 250.
proof. rewrite layer7_root_122 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_123 : W32.to_sint (twiddle 250) = -1362209.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_123 : roots (126) 123 = 4606686.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_123 /=. qed.
lemma layer7_root_spec_123 : roots (126) 123 = root_spec 251.
proof. rewrite layer7_root_123 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_124 : W32.to_sint (twiddle 251) = 3937738.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_124 : roots (126) 124 = 1900052.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_124 /=. qed.
lemma layer7_root_spec_124 : roots (126) 124 = root_spec 252.
proof. rewrite layer7_root_124 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_125 : W32.to_sint (twiddle 252) = 1400424.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_125 : roots (126) 125 = 7598542.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_125 /=. qed.
lemma layer7_root_spec_125 : roots (126) 125 = root_spec 253.
proof. rewrite layer7_root_125 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_126 : W32.to_sint (twiddle 253) = -846154.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_126 : roots (126) 126 = 1054478.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_126 /=. qed.
lemma layer7_root_spec_126 : roots (126) 126 = root_spec 254.
proof. rewrite layer7_root_126 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddle_value_127 : W32.to_sint (twiddle 254) = 1976782.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer7_root_127 : roots (126) 127 = 7648983.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer7_twiddle_value_127 /=. qed.
lemma layer7_root_spec_127 : roots (126) 127 = root_spec 255.
proof. rewrite layer7_root_127 /root_spec /reverse8; by simplify. qed.

lemma layer7_twiddles : twiddles_valid (126) 128.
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
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (126) /\ lAYER=0 ==>
    Layer7.Shared.stage ap res.`1 1 128 (MLDSALayer.roots (126)) /\
    Layer7.output_bound res.`1 /\ res.`2=W64.of_int 254].
proof.
move=> Hi.
have H := Layer7.layer_functional ap 0 1 128 (126)
  layer7_admissible _ _ _ _ _ _ layer7_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer7_layer_total (ap : BArray1024.t) :
  Layer7.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (126) /\ lAYER=0 ==>
    Layer7.Shared.stage ap res.`1 1 128 (MLDSALayer.roots (126)) /\
    Layer7.output_bound res.`1 /\ res.`2=W64.of_int 254] = 1%r.
proof.
move=> Hi.
have H := Layer7.layer_total ap 0 1 128 (126)
  layer7_admissible _ _ _ _ _ _ layer7_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer7_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (126) /\ lAYER=0 /\ Layer7.input_bound ap ==>
    Layer7.Shared.stage ap res.`1 1 128 (MLDSALayer.roots (126)) /\
    Layer7.output_bound res.`1 /\ res.`2=W64.of_int 254].
proof.
case (Layer7.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer7_layer_functional ap Hi) => /#.
qed.
