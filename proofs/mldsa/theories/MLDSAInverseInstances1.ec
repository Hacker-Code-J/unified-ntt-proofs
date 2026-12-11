(* Generated concrete inverse stage 1; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer1 with
  op input_limit <- 16760834.

lemma layer1_admissible : Layer1.admissible.
proof. by rewrite /Layer1.admissible /Layer1.output_limit /=. qed.

lemma layer1_twiddle_value_0 : W32.to_sint (twiddle 126) = 3839961.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_1 : W32.to_sint (twiddle 125) = -3628969.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_2 : W32.to_sint (twiddle 124) = -3881060.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_3 : W32.to_sint (twiddle 123) = -3019102.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_4 : W32.to_sint (twiddle 122) = -1439742.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_5 : W32.to_sint (twiddle 121) = -812732.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_6 : W32.to_sint (twiddle 120) = -1584928.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_7 : W32.to_sint (twiddle 119) = 1285669.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_8 : W32.to_sint (twiddle 118) = 1341330.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_9 : W32.to_sint (twiddle 117) = 1315589.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_10 : W32.to_sint (twiddle 116) = -177440.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_11 : W32.to_sint (twiddle 115) = -2409325.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_12 : W32.to_sint (twiddle 114) = -1851402.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_13 : W32.to_sint (twiddle 113) = 3159746.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_14 : W32.to_sint (twiddle 112) = -3553272.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_15 : W32.to_sint (twiddle 111) = 189548.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_16 : W32.to_sint (twiddle 110) = -1316856.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_17 : W32.to_sint (twiddle 109) = 759969.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_18 : W32.to_sint (twiddle 108) = -210977.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_19 : W32.to_sint (twiddle 107) = 2389356.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_20 : W32.to_sint (twiddle 106) = -3249728.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_21 : W32.to_sint (twiddle 105) = 1653064.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_22 : W32.to_sint (twiddle 104) = -8578.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_23 : W32.to_sint (twiddle 103) = -3724342.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_24 : W32.to_sint (twiddle 102) = 3958618.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_25 : W32.to_sint (twiddle 101) = 904516.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_26 : W32.to_sint (twiddle 100) = -1100098.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_27 : W32.to_sint (twiddle 99) = 44288.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_28 : W32.to_sint (twiddle 98) = 3097992.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_29 : W32.to_sint (twiddle 97) = 508951.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_30 : W32.to_sint (twiddle 96) = 264944.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_31 : W32.to_sint (twiddle 95) = -3343383.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_32 : W32.to_sint (twiddle 94) = -1430430.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_33 : W32.to_sint (twiddle 93) = 1852771.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_34 : W32.to_sint (twiddle 92) = 1349076.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_35 : W32.to_sint (twiddle 91) = -381987.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_36 : W32.to_sint (twiddle 90) = -1308169.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_37 : W32.to_sint (twiddle 89) = -22981.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_38 : W32.to_sint (twiddle 88) = -1228525.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_39 : W32.to_sint (twiddle 87) = -671102.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_40 : W32.to_sint (twiddle 86) = -2477047.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_41 : W32.to_sint (twiddle 85) = -411027.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_42 : W32.to_sint (twiddle 84) = -3693493.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_43 : W32.to_sint (twiddle 83) = -2967645.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_44 : W32.to_sint (twiddle 82) = 2715295.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_45 : W32.to_sint (twiddle 81) = 2147896.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_46 : W32.to_sint (twiddle 80) = -983419.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_47 : W32.to_sint (twiddle 79) = 3412210.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_48 : W32.to_sint (twiddle 78) = 126922.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_49 : W32.to_sint (twiddle 77) = -3632928.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_50 : W32.to_sint (twiddle 76) = -3157330.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_51 : W32.to_sint (twiddle 75) = -3190144.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_52 : W32.to_sint (twiddle 74) = -1000202.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_53 : W32.to_sint (twiddle 73) = -4083598.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_54 : W32.to_sint (twiddle 72) = 1939314.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_55 : W32.to_sint (twiddle 71) = -1257611.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_56 : W32.to_sint (twiddle 70) = -1585221.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_57 : W32.to_sint (twiddle 69) = 2176455.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_58 : W32.to_sint (twiddle 68) = 3475950.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_59 : W32.to_sint (twiddle 67) = -1452451.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_60 : W32.to_sint (twiddle 66) = -3041255.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_61 : W32.to_sint (twiddle 65) = -3677745.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_62 : W32.to_sint (twiddle 64) = -1528703.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_twiddle_value_63 : W32.to_sint (twiddle 63) = -3930395.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer1_twiddles : twiddles_valid 127 64.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer1_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer1_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer1_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer1_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer1_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer1_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer1_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer1_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer1_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer1_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer1_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer1_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer1_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer1_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer1_twiddle_value_14 /=.
case (b = 15) => E15.
+ by rewrite E15 /= layer1_twiddle_value_15 /=.
case (b = 16) => E16.
+ by rewrite E16 /= layer1_twiddle_value_16 /=.
case (b = 17) => E17.
+ by rewrite E17 /= layer1_twiddle_value_17 /=.
case (b = 18) => E18.
+ by rewrite E18 /= layer1_twiddle_value_18 /=.
case (b = 19) => E19.
+ by rewrite E19 /= layer1_twiddle_value_19 /=.
case (b = 20) => E20.
+ by rewrite E20 /= layer1_twiddle_value_20 /=.
case (b = 21) => E21.
+ by rewrite E21 /= layer1_twiddle_value_21 /=.
case (b = 22) => E22.
+ by rewrite E22 /= layer1_twiddle_value_22 /=.
case (b = 23) => E23.
+ by rewrite E23 /= layer1_twiddle_value_23 /=.
case (b = 24) => E24.
+ by rewrite E24 /= layer1_twiddle_value_24 /=.
case (b = 25) => E25.
+ by rewrite E25 /= layer1_twiddle_value_25 /=.
case (b = 26) => E26.
+ by rewrite E26 /= layer1_twiddle_value_26 /=.
case (b = 27) => E27.
+ by rewrite E27 /= layer1_twiddle_value_27 /=.
case (b = 28) => E28.
+ by rewrite E28 /= layer1_twiddle_value_28 /=.
case (b = 29) => E29.
+ by rewrite E29 /= layer1_twiddle_value_29 /=.
case (b = 30) => E30.
+ by rewrite E30 /= layer1_twiddle_value_30 /=.
case (b = 31) => E31.
+ by rewrite E31 /= layer1_twiddle_value_31 /=.
case (b = 32) => E32.
+ by rewrite E32 /= layer1_twiddle_value_32 /=.
case (b = 33) => E33.
+ by rewrite E33 /= layer1_twiddle_value_33 /=.
case (b = 34) => E34.
+ by rewrite E34 /= layer1_twiddle_value_34 /=.
case (b = 35) => E35.
+ by rewrite E35 /= layer1_twiddle_value_35 /=.
case (b = 36) => E36.
+ by rewrite E36 /= layer1_twiddle_value_36 /=.
case (b = 37) => E37.
+ by rewrite E37 /= layer1_twiddle_value_37 /=.
case (b = 38) => E38.
+ by rewrite E38 /= layer1_twiddle_value_38 /=.
case (b = 39) => E39.
+ by rewrite E39 /= layer1_twiddle_value_39 /=.
case (b = 40) => E40.
+ by rewrite E40 /= layer1_twiddle_value_40 /=.
case (b = 41) => E41.
+ by rewrite E41 /= layer1_twiddle_value_41 /=.
case (b = 42) => E42.
+ by rewrite E42 /= layer1_twiddle_value_42 /=.
case (b = 43) => E43.
+ by rewrite E43 /= layer1_twiddle_value_43 /=.
case (b = 44) => E44.
+ by rewrite E44 /= layer1_twiddle_value_44 /=.
case (b = 45) => E45.
+ by rewrite E45 /= layer1_twiddle_value_45 /=.
case (b = 46) => E46.
+ by rewrite E46 /= layer1_twiddle_value_46 /=.
case (b = 47) => E47.
+ by rewrite E47 /= layer1_twiddle_value_47 /=.
case (b = 48) => E48.
+ by rewrite E48 /= layer1_twiddle_value_48 /=.
case (b = 49) => E49.
+ by rewrite E49 /= layer1_twiddle_value_49 /=.
case (b = 50) => E50.
+ by rewrite E50 /= layer1_twiddle_value_50 /=.
case (b = 51) => E51.
+ by rewrite E51 /= layer1_twiddle_value_51 /=.
case (b = 52) => E52.
+ by rewrite E52 /= layer1_twiddle_value_52 /=.
case (b = 53) => E53.
+ by rewrite E53 /= layer1_twiddle_value_53 /=.
case (b = 54) => E54.
+ by rewrite E54 /= layer1_twiddle_value_54 /=.
case (b = 55) => E55.
+ by rewrite E55 /= layer1_twiddle_value_55 /=.
case (b = 56) => E56.
+ by rewrite E56 /= layer1_twiddle_value_56 /=.
case (b = 57) => E57.
+ by rewrite E57 /= layer1_twiddle_value_57 /=.
case (b = 58) => E58.
+ by rewrite E58 /= layer1_twiddle_value_58 /=.
case (b = 59) => E59.
+ by rewrite E59 /= layer1_twiddle_value_59 /=.
case (b = 60) => E60.
+ by rewrite E60 /= layer1_twiddle_value_60 /=.
case (b = 61) => E61.
+ by rewrite E61 /= layer1_twiddle_value_61 /=.
case (b = 62) => E62.
+ by rewrite E62 /= layer1_twiddle_value_62 /=.
have -> : b = 63 by smt().
by rewrite /= layer1_twiddle_value_63 /=.
qed.

lemma layer1_functional (ap:BArray1024.t) :
  Layer1.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 127 /\ lAYER=1 ==>
    Layer1.Shared.stage ap res.`1 2 64 (MLDSAInverseLayer.roots 127) /\
    Layer1.output_bound res.`1 /\ res.`2=W64.of_int 63].
proof.
move=> Hi.
have H := Layer1.layer_functional ap 1 2 64 127
  layer1_admissible _ _ _ _ _ _ layer1_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer1_total (ap:BArray1024.t) :
  Layer1.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 127 /\ lAYER=1 ==>
    Layer1.Shared.stage ap res.`1 2 64 (MLDSAInverseLayer.roots 127) /\
    Layer1.output_bound res.`1 /\ res.`2=W64.of_int 63] = 1%r.
proof.
move=> Hi.
have H := Layer1.layer_total ap 1 2 64 127
  layer1_admissible _ _ _ _ _ _ layer1_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer1_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 127 /\ lAYER=1 /\ Layer1.input_bound ap ==>
    Layer1.Shared.stage ap res.`1 2 64 (MLDSAInverseLayer.roots 127) /\
    Layer1.output_bound res.`1 /\ res.`2=W64.of_int 63].
proof.
case (Layer1.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer1_functional ap Hi) => /#.
qed.
