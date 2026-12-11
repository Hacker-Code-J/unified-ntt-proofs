(* Generated concrete inverse stage 0; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer0 with
  op input_limit <- 8380417.

lemma layer0_admissible : Layer0.admissible.
proof. by rewrite /Layer0.admissible /Layer0.output_limit /=. qed.

lemma layer0_twiddle_value_0 : W32.to_sint (twiddle 254) = 1976782.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_1 : W32.to_sint (twiddle 253) = -846154.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_2 : W32.to_sint (twiddle 252) = 1400424.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_3 : W32.to_sint (twiddle 251) = 3937738.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_4 : W32.to_sint (twiddle 250) = -1362209.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_5 : W32.to_sint (twiddle 249) = -48306.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_6 : W32.to_sint (twiddle 248) = 3919660.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_7 : W32.to_sint (twiddle 247) = -554416.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_8 : W32.to_sint (twiddle 246) = -3545687.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_9 : W32.to_sint (twiddle 245) = 1612842.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_10 : W32.to_sint (twiddle 244) = -976891.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_11 : W32.to_sint (twiddle 243) = 183443.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_12 : W32.to_sint (twiddle 242) = -2286327.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_13 : W32.to_sint (twiddle 241) = -420899.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_14 : W32.to_sint (twiddle 240) = -2235985.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_15 : W32.to_sint (twiddle 239) = -2939036.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_16 : W32.to_sint (twiddle 238) = -3833893.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_17 : W32.to_sint (twiddle 237) = -260646.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_18 : W32.to_sint (twiddle 236) = -1104333.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_19 : W32.to_sint (twiddle 235) = -1667432.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_20 : W32.to_sint (twiddle 234) = 1910376.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_21 : W32.to_sint (twiddle 233) = -1803090.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_22 : W32.to_sint (twiddle 232) = 1723600.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_23 : W32.to_sint (twiddle 231) = -426683.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_24 : W32.to_sint (twiddle 230) = 472078.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_25 : W32.to_sint (twiddle 229) = 1717735.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_26 : W32.to_sint (twiddle 228) = -975884.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_27 : W32.to_sint (twiddle 227) = 2213111.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_28 : W32.to_sint (twiddle 226) = 269760.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_29 : W32.to_sint (twiddle 225) = 3866901.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_30 : W32.to_sint (twiddle 224) = 3523897.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_31 : W32.to_sint (twiddle 223) = -3038916.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_32 : W32.to_sint (twiddle 222) = -1799107.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_33 : W32.to_sint (twiddle 221) = -3694233.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_34 : W32.to_sint (twiddle 220) = 1652634.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_35 : W32.to_sint (twiddle 219) = 810149.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_36 : W32.to_sint (twiddle 218) = 3014001.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_37 : W32.to_sint (twiddle 217) = 1616392.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_38 : W32.to_sint (twiddle 216) = 162844.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_39 : W32.to_sint (twiddle 215) = -3183426.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_40 : W32.to_sint (twiddle 214) = -1207385.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_41 : W32.to_sint (twiddle 213) = 185531.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_42 : W32.to_sint (twiddle 212) = 3369112.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_43 : W32.to_sint (twiddle 211) = 1957272.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_44 : W32.to_sint (twiddle 210) = -164721.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_45 : W32.to_sint (twiddle 209) = 2454455.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_46 : W32.to_sint (twiddle 208) = 2432395.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_47 : W32.to_sint (twiddle 207) = -2013608.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_48 : W32.to_sint (twiddle 206) = -3776993.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_49 : W32.to_sint (twiddle 205) = 594136.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_50 : W32.to_sint (twiddle 204) = -3724270.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_51 : W32.to_sint (twiddle 203) = -2584293.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_52 : W32.to_sint (twiddle 202) = -1846953.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_53 : W32.to_sint (twiddle 201) = -1671176.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_54 : W32.to_sint (twiddle 200) = -2831860.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_55 : W32.to_sint (twiddle 199) = -542412.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_56 : W32.to_sint (twiddle 198) = 3406031.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_57 : W32.to_sint (twiddle 197) = 2235880.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_58 : W32.to_sint (twiddle 196) = 777191.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_59 : W32.to_sint (twiddle 195) = 1500165.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_60 : W32.to_sint (twiddle 194) = -1374803.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_61 : W32.to_sint (twiddle 193) = -2546312.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_62 : W32.to_sint (twiddle 192) = 1917081.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_63 : W32.to_sint (twiddle 191) = -1279661.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_64 : W32.to_sint (twiddle 190) = -1962642.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_65 : W32.to_sint (twiddle 189) = 3306115.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_66 : W32.to_sint (twiddle 188) = 1312455.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_67 : W32.to_sint (twiddle 187) = -451100.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_68 : W32.to_sint (twiddle 186) = -1430225.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_69 : W32.to_sint (twiddle 185) = -3318210.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_70 : W32.to_sint (twiddle 184) = 1237275.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_71 : W32.to_sint (twiddle 183) = -1333058.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_72 : W32.to_sint (twiddle 182) = -1050970.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_73 : W32.to_sint (twiddle 181) = 1903435.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_74 : W32.to_sint (twiddle 180) = 1869119.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_75 : W32.to_sint (twiddle 179) = -2994039.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_76 : W32.to_sint (twiddle 178) = -3548272.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_77 : W32.to_sint (twiddle 177) = 2635921.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_78 : W32.to_sint (twiddle 176) = 1250494.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_79 : W32.to_sint (twiddle 175) = -3767016.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_80 : W32.to_sint (twiddle 174) = 1595974.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_81 : W32.to_sint (twiddle 173) = 2486353.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_82 : W32.to_sint (twiddle 172) = 1247620.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_83 : W32.to_sint (twiddle 171) = 4055324.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_84 : W32.to_sint (twiddle 170) = 1265009.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_85 : W32.to_sint (twiddle 169) = -2590150.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_86 : W32.to_sint (twiddle 168) = 2691481.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_87 : W32.to_sint (twiddle 167) = 2842341.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_88 : W32.to_sint (twiddle 166) = 203044.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_89 : W32.to_sint (twiddle 165) = 1735879.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_90 : W32.to_sint (twiddle 164) = -3342277.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_91 : W32.to_sint (twiddle 163) = 3437287.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_92 : W32.to_sint (twiddle 162) = 4108315.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_93 : W32.to_sint (twiddle 161) = -2437823.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_94 : W32.to_sint (twiddle 160) = 286988.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_95 : W32.to_sint (twiddle 159) = 342297.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_96 : W32.to_sint (twiddle 158) = -3595838.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_97 : W32.to_sint (twiddle 157) = -768622.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_98 : W32.to_sint (twiddle 156) = -525098.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_99 : W32.to_sint (twiddle 155) = -3556995.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_100 : W32.to_sint (twiddle 154) = 3207046.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_101 : W32.to_sint (twiddle 153) = 2031748.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_102 : W32.to_sint (twiddle 152) = -3122442.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_103 : W32.to_sint (twiddle 151) = -655327.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_104 : W32.to_sint (twiddle 150) = -522500.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_105 : W32.to_sint (twiddle 149) = -43260.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_106 : W32.to_sint (twiddle 148) = -1613174.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_107 : W32.to_sint (twiddle 147) = 495491.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_108 : W32.to_sint (twiddle 146) = 819034.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_109 : W32.to_sint (twiddle 145) = 909542.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_110 : W32.to_sint (twiddle 144) = 1859098.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_111 : W32.to_sint (twiddle 143) = 900702.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_112 : W32.to_sint (twiddle 142) = -3193378.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_113 : W32.to_sint (twiddle 141) = -1197226.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_114 : W32.to_sint (twiddle 140) = -3759364.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_115 : W32.to_sint (twiddle 139) = -3520352.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_116 : W32.to_sint (twiddle 138) = 3513181.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_117 : W32.to_sint (twiddle 137) = -1235728.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_118 : W32.to_sint (twiddle 136) = 2434439.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_119 : W32.to_sint (twiddle 135) = 266997.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_120 : W32.to_sint (twiddle 134) = -3562462.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_121 : W32.to_sint (twiddle 133) = -2446433.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_122 : W32.to_sint (twiddle 132) = 2244091.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_123 : W32.to_sint (twiddle 131) = -3342478.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_124 : W32.to_sint (twiddle 130) = 3817976.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_125 : W32.to_sint (twiddle 129) = 2316500.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_126 : W32.to_sint (twiddle 128) = 3407706.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_twiddle_value_127 : W32.to_sint (twiddle 127) = 2091667.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer0_twiddles : twiddles_valid 255 128.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer0_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer0_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer0_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer0_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer0_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer0_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer0_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer0_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer0_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer0_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer0_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer0_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer0_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer0_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer0_twiddle_value_14 /=.
case (b = 15) => E15.
+ by rewrite E15 /= layer0_twiddle_value_15 /=.
case (b = 16) => E16.
+ by rewrite E16 /= layer0_twiddle_value_16 /=.
case (b = 17) => E17.
+ by rewrite E17 /= layer0_twiddle_value_17 /=.
case (b = 18) => E18.
+ by rewrite E18 /= layer0_twiddle_value_18 /=.
case (b = 19) => E19.
+ by rewrite E19 /= layer0_twiddle_value_19 /=.
case (b = 20) => E20.
+ by rewrite E20 /= layer0_twiddle_value_20 /=.
case (b = 21) => E21.
+ by rewrite E21 /= layer0_twiddle_value_21 /=.
case (b = 22) => E22.
+ by rewrite E22 /= layer0_twiddle_value_22 /=.
case (b = 23) => E23.
+ by rewrite E23 /= layer0_twiddle_value_23 /=.
case (b = 24) => E24.
+ by rewrite E24 /= layer0_twiddle_value_24 /=.
case (b = 25) => E25.
+ by rewrite E25 /= layer0_twiddle_value_25 /=.
case (b = 26) => E26.
+ by rewrite E26 /= layer0_twiddle_value_26 /=.
case (b = 27) => E27.
+ by rewrite E27 /= layer0_twiddle_value_27 /=.
case (b = 28) => E28.
+ by rewrite E28 /= layer0_twiddle_value_28 /=.
case (b = 29) => E29.
+ by rewrite E29 /= layer0_twiddle_value_29 /=.
case (b = 30) => E30.
+ by rewrite E30 /= layer0_twiddle_value_30 /=.
case (b = 31) => E31.
+ by rewrite E31 /= layer0_twiddle_value_31 /=.
case (b = 32) => E32.
+ by rewrite E32 /= layer0_twiddle_value_32 /=.
case (b = 33) => E33.
+ by rewrite E33 /= layer0_twiddle_value_33 /=.
case (b = 34) => E34.
+ by rewrite E34 /= layer0_twiddle_value_34 /=.
case (b = 35) => E35.
+ by rewrite E35 /= layer0_twiddle_value_35 /=.
case (b = 36) => E36.
+ by rewrite E36 /= layer0_twiddle_value_36 /=.
case (b = 37) => E37.
+ by rewrite E37 /= layer0_twiddle_value_37 /=.
case (b = 38) => E38.
+ by rewrite E38 /= layer0_twiddle_value_38 /=.
case (b = 39) => E39.
+ by rewrite E39 /= layer0_twiddle_value_39 /=.
case (b = 40) => E40.
+ by rewrite E40 /= layer0_twiddle_value_40 /=.
case (b = 41) => E41.
+ by rewrite E41 /= layer0_twiddle_value_41 /=.
case (b = 42) => E42.
+ by rewrite E42 /= layer0_twiddle_value_42 /=.
case (b = 43) => E43.
+ by rewrite E43 /= layer0_twiddle_value_43 /=.
case (b = 44) => E44.
+ by rewrite E44 /= layer0_twiddle_value_44 /=.
case (b = 45) => E45.
+ by rewrite E45 /= layer0_twiddle_value_45 /=.
case (b = 46) => E46.
+ by rewrite E46 /= layer0_twiddle_value_46 /=.
case (b = 47) => E47.
+ by rewrite E47 /= layer0_twiddle_value_47 /=.
case (b = 48) => E48.
+ by rewrite E48 /= layer0_twiddle_value_48 /=.
case (b = 49) => E49.
+ by rewrite E49 /= layer0_twiddle_value_49 /=.
case (b = 50) => E50.
+ by rewrite E50 /= layer0_twiddle_value_50 /=.
case (b = 51) => E51.
+ by rewrite E51 /= layer0_twiddle_value_51 /=.
case (b = 52) => E52.
+ by rewrite E52 /= layer0_twiddle_value_52 /=.
case (b = 53) => E53.
+ by rewrite E53 /= layer0_twiddle_value_53 /=.
case (b = 54) => E54.
+ by rewrite E54 /= layer0_twiddle_value_54 /=.
case (b = 55) => E55.
+ by rewrite E55 /= layer0_twiddle_value_55 /=.
case (b = 56) => E56.
+ by rewrite E56 /= layer0_twiddle_value_56 /=.
case (b = 57) => E57.
+ by rewrite E57 /= layer0_twiddle_value_57 /=.
case (b = 58) => E58.
+ by rewrite E58 /= layer0_twiddle_value_58 /=.
case (b = 59) => E59.
+ by rewrite E59 /= layer0_twiddle_value_59 /=.
case (b = 60) => E60.
+ by rewrite E60 /= layer0_twiddle_value_60 /=.
case (b = 61) => E61.
+ by rewrite E61 /= layer0_twiddle_value_61 /=.
case (b = 62) => E62.
+ by rewrite E62 /= layer0_twiddle_value_62 /=.
case (b = 63) => E63.
+ by rewrite E63 /= layer0_twiddle_value_63 /=.
case (b = 64) => E64.
+ by rewrite E64 /= layer0_twiddle_value_64 /=.
case (b = 65) => E65.
+ by rewrite E65 /= layer0_twiddle_value_65 /=.
case (b = 66) => E66.
+ by rewrite E66 /= layer0_twiddle_value_66 /=.
case (b = 67) => E67.
+ by rewrite E67 /= layer0_twiddle_value_67 /=.
case (b = 68) => E68.
+ by rewrite E68 /= layer0_twiddle_value_68 /=.
case (b = 69) => E69.
+ by rewrite E69 /= layer0_twiddle_value_69 /=.
case (b = 70) => E70.
+ by rewrite E70 /= layer0_twiddle_value_70 /=.
case (b = 71) => E71.
+ by rewrite E71 /= layer0_twiddle_value_71 /=.
case (b = 72) => E72.
+ by rewrite E72 /= layer0_twiddle_value_72 /=.
case (b = 73) => E73.
+ by rewrite E73 /= layer0_twiddle_value_73 /=.
case (b = 74) => E74.
+ by rewrite E74 /= layer0_twiddle_value_74 /=.
case (b = 75) => E75.
+ by rewrite E75 /= layer0_twiddle_value_75 /=.
case (b = 76) => E76.
+ by rewrite E76 /= layer0_twiddle_value_76 /=.
case (b = 77) => E77.
+ by rewrite E77 /= layer0_twiddle_value_77 /=.
case (b = 78) => E78.
+ by rewrite E78 /= layer0_twiddle_value_78 /=.
case (b = 79) => E79.
+ by rewrite E79 /= layer0_twiddle_value_79 /=.
case (b = 80) => E80.
+ by rewrite E80 /= layer0_twiddle_value_80 /=.
case (b = 81) => E81.
+ by rewrite E81 /= layer0_twiddle_value_81 /=.
case (b = 82) => E82.
+ by rewrite E82 /= layer0_twiddle_value_82 /=.
case (b = 83) => E83.
+ by rewrite E83 /= layer0_twiddle_value_83 /=.
case (b = 84) => E84.
+ by rewrite E84 /= layer0_twiddle_value_84 /=.
case (b = 85) => E85.
+ by rewrite E85 /= layer0_twiddle_value_85 /=.
case (b = 86) => E86.
+ by rewrite E86 /= layer0_twiddle_value_86 /=.
case (b = 87) => E87.
+ by rewrite E87 /= layer0_twiddle_value_87 /=.
case (b = 88) => E88.
+ by rewrite E88 /= layer0_twiddle_value_88 /=.
case (b = 89) => E89.
+ by rewrite E89 /= layer0_twiddle_value_89 /=.
case (b = 90) => E90.
+ by rewrite E90 /= layer0_twiddle_value_90 /=.
case (b = 91) => E91.
+ by rewrite E91 /= layer0_twiddle_value_91 /=.
case (b = 92) => E92.
+ by rewrite E92 /= layer0_twiddle_value_92 /=.
case (b = 93) => E93.
+ by rewrite E93 /= layer0_twiddle_value_93 /=.
case (b = 94) => E94.
+ by rewrite E94 /= layer0_twiddle_value_94 /=.
case (b = 95) => E95.
+ by rewrite E95 /= layer0_twiddle_value_95 /=.
case (b = 96) => E96.
+ by rewrite E96 /= layer0_twiddle_value_96 /=.
case (b = 97) => E97.
+ by rewrite E97 /= layer0_twiddle_value_97 /=.
case (b = 98) => E98.
+ by rewrite E98 /= layer0_twiddle_value_98 /=.
case (b = 99) => E99.
+ by rewrite E99 /= layer0_twiddle_value_99 /=.
case (b = 100) => E100.
+ by rewrite E100 /= layer0_twiddle_value_100 /=.
case (b = 101) => E101.
+ by rewrite E101 /= layer0_twiddle_value_101 /=.
case (b = 102) => E102.
+ by rewrite E102 /= layer0_twiddle_value_102 /=.
case (b = 103) => E103.
+ by rewrite E103 /= layer0_twiddle_value_103 /=.
case (b = 104) => E104.
+ by rewrite E104 /= layer0_twiddle_value_104 /=.
case (b = 105) => E105.
+ by rewrite E105 /= layer0_twiddle_value_105 /=.
case (b = 106) => E106.
+ by rewrite E106 /= layer0_twiddle_value_106 /=.
case (b = 107) => E107.
+ by rewrite E107 /= layer0_twiddle_value_107 /=.
case (b = 108) => E108.
+ by rewrite E108 /= layer0_twiddle_value_108 /=.
case (b = 109) => E109.
+ by rewrite E109 /= layer0_twiddle_value_109 /=.
case (b = 110) => E110.
+ by rewrite E110 /= layer0_twiddle_value_110 /=.
case (b = 111) => E111.
+ by rewrite E111 /= layer0_twiddle_value_111 /=.
case (b = 112) => E112.
+ by rewrite E112 /= layer0_twiddle_value_112 /=.
case (b = 113) => E113.
+ by rewrite E113 /= layer0_twiddle_value_113 /=.
case (b = 114) => E114.
+ by rewrite E114 /= layer0_twiddle_value_114 /=.
case (b = 115) => E115.
+ by rewrite E115 /= layer0_twiddle_value_115 /=.
case (b = 116) => E116.
+ by rewrite E116 /= layer0_twiddle_value_116 /=.
case (b = 117) => E117.
+ by rewrite E117 /= layer0_twiddle_value_117 /=.
case (b = 118) => E118.
+ by rewrite E118 /= layer0_twiddle_value_118 /=.
case (b = 119) => E119.
+ by rewrite E119 /= layer0_twiddle_value_119 /=.
case (b = 120) => E120.
+ by rewrite E120 /= layer0_twiddle_value_120 /=.
case (b = 121) => E121.
+ by rewrite E121 /= layer0_twiddle_value_121 /=.
case (b = 122) => E122.
+ by rewrite E122 /= layer0_twiddle_value_122 /=.
case (b = 123) => E123.
+ by rewrite E123 /= layer0_twiddle_value_123 /=.
case (b = 124) => E124.
+ by rewrite E124 /= layer0_twiddle_value_124 /=.
case (b = 125) => E125.
+ by rewrite E125 /= layer0_twiddle_value_125 /=.
case (b = 126) => E126.
+ by rewrite E126 /= layer0_twiddle_value_126 /=.
have -> : b = 127 by smt().
by rewrite /= layer0_twiddle_value_127 /=.
qed.

lemma layer0_functional (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 255 /\ lAYER=0 ==>
    Layer0.Shared.stage ap res.`1 1 128 (MLDSAInverseLayer.roots 255) /\
    Layer0.output_bound res.`1 /\ res.`2=W64.of_int 127].
proof.
move=> Hi.
have H := Layer0.layer_functional ap 0 1 128 255
  layer0_admissible _ _ _ _ _ _ layer0_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer0_total (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 255 /\ lAYER=0 ==>
    Layer0.Shared.stage ap res.`1 1 128 (MLDSAInverseLayer.roots 255) /\
    Layer0.output_bound res.`1 /\ res.`2=W64.of_int 127] = 1%r.
proof.
move=> Hi.
have H := Layer0.layer_total ap 0 1 128 255
  layer0_admissible _ _ _ _ _ _ layer0_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer0_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 255 /\ lAYER=0 /\ Layer0.input_bound ap ==>
    Layer0.Shared.stage ap res.`1 1 128 (MLDSAInverseLayer.roots 255) /\
    Layer0.output_bound res.`1 /\ res.`2=W64.of_int 127].
proof.
case (Layer0.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer0_functional ap Hi) => /#.
qed.
