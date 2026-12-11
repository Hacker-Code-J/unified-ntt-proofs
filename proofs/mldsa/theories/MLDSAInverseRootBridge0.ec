(* Actual source-model reciprocal roots for inverse stage 0. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage0_pair_0 : (MLDSALayer.roots (126) 0 * MLDSAInverseLayer.roots 255 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_1 : (MLDSALayer.roots (126) 1 * MLDSAInverseLayer.roots 255 1) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_2 : (MLDSALayer.roots (126) 2 * MLDSAInverseLayer.roots 255 2) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_3 : (MLDSALayer.roots (126) 3 * MLDSAInverseLayer.roots 255 3) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_4 : (MLDSALayer.roots (126) 4 * MLDSAInverseLayer.roots 255 4) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_5 : (MLDSALayer.roots (126) 5 * MLDSAInverseLayer.roots 255 5) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_6 : (MLDSALayer.roots (126) 6 * MLDSAInverseLayer.roots 255 6) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_7 : (MLDSALayer.roots (126) 7 * MLDSAInverseLayer.roots 255 7) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_8 : (MLDSALayer.roots (126) 8 * MLDSAInverseLayer.roots 255 8) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_9 : (MLDSALayer.roots (126) 9 * MLDSAInverseLayer.roots 255 9) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_10 : (MLDSALayer.roots (126) 10 * MLDSAInverseLayer.roots 255 10) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_11 : (MLDSALayer.roots (126) 11 * MLDSAInverseLayer.roots 255 11) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_12 : (MLDSALayer.roots (126) 12 * MLDSAInverseLayer.roots 255 12) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_13 : (MLDSALayer.roots (126) 13 * MLDSAInverseLayer.roots 255 13) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_14 : (MLDSALayer.roots (126) 14 * MLDSAInverseLayer.roots 255 14) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_15 : (MLDSALayer.roots (126) 15 * MLDSAInverseLayer.roots 255 15) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_16 : (MLDSALayer.roots (126) 16 * MLDSAInverseLayer.roots 255 16) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_17 : (MLDSALayer.roots (126) 17 * MLDSAInverseLayer.roots 255 17) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_18 : (MLDSALayer.roots (126) 18 * MLDSAInverseLayer.roots 255 18) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_19 : (MLDSALayer.roots (126) 19 * MLDSAInverseLayer.roots 255 19) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_20 : (MLDSALayer.roots (126) 20 * MLDSAInverseLayer.roots 255 20) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_21 : (MLDSALayer.roots (126) 21 * MLDSAInverseLayer.roots 255 21) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_22 : (MLDSALayer.roots (126) 22 * MLDSAInverseLayer.roots 255 22) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_23 : (MLDSALayer.roots (126) 23 * MLDSAInverseLayer.roots 255 23) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_24 : (MLDSALayer.roots (126) 24 * MLDSAInverseLayer.roots 255 24) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_25 : (MLDSALayer.roots (126) 25 * MLDSAInverseLayer.roots 255 25) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_26 : (MLDSALayer.roots (126) 26 * MLDSAInverseLayer.roots 255 26) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_27 : (MLDSALayer.roots (126) 27 * MLDSAInverseLayer.roots 255 27) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_28 : (MLDSALayer.roots (126) 28 * MLDSAInverseLayer.roots 255 28) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_29 : (MLDSALayer.roots (126) 29 * MLDSAInverseLayer.roots 255 29) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_30 : (MLDSALayer.roots (126) 30 * MLDSAInverseLayer.roots 255 30) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_31 : (MLDSALayer.roots (126) 31 * MLDSAInverseLayer.roots 255 31) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_32 : (MLDSALayer.roots (126) 32 * MLDSAInverseLayer.roots 255 32) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_33 : (MLDSALayer.roots (126) 33 * MLDSAInverseLayer.roots 255 33) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_34 : (MLDSALayer.roots (126) 34 * MLDSAInverseLayer.roots 255 34) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_35 : (MLDSALayer.roots (126) 35 * MLDSAInverseLayer.roots 255 35) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_36 : (MLDSALayer.roots (126) 36 * MLDSAInverseLayer.roots 255 36) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_37 : (MLDSALayer.roots (126) 37 * MLDSAInverseLayer.roots 255 37) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_38 : (MLDSALayer.roots (126) 38 * MLDSAInverseLayer.roots 255 38) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_39 : (MLDSALayer.roots (126) 39 * MLDSAInverseLayer.roots 255 39) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_40 : (MLDSALayer.roots (126) 40 * MLDSAInverseLayer.roots 255 40) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_41 : (MLDSALayer.roots (126) 41 * MLDSAInverseLayer.roots 255 41) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_42 : (MLDSALayer.roots (126) 42 * MLDSAInverseLayer.roots 255 42) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_43 : (MLDSALayer.roots (126) 43 * MLDSAInverseLayer.roots 255 43) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_44 : (MLDSALayer.roots (126) 44 * MLDSAInverseLayer.roots 255 44) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_45 : (MLDSALayer.roots (126) 45 * MLDSAInverseLayer.roots 255 45) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_46 : (MLDSALayer.roots (126) 46 * MLDSAInverseLayer.roots 255 46) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_47 : (MLDSALayer.roots (126) 47 * MLDSAInverseLayer.roots 255 47) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_48 : (MLDSALayer.roots (126) 48 * MLDSAInverseLayer.roots 255 48) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_49 : (MLDSALayer.roots (126) 49 * MLDSAInverseLayer.roots 255 49) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_50 : (MLDSALayer.roots (126) 50 * MLDSAInverseLayer.roots 255 50) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_51 : (MLDSALayer.roots (126) 51 * MLDSAInverseLayer.roots 255 51) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_52 : (MLDSALayer.roots (126) 52 * MLDSAInverseLayer.roots 255 52) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_53 : (MLDSALayer.roots (126) 53 * MLDSAInverseLayer.roots 255 53) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_54 : (MLDSALayer.roots (126) 54 * MLDSAInverseLayer.roots 255 54) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_55 : (MLDSALayer.roots (126) 55 * MLDSAInverseLayer.roots 255 55) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_56 : (MLDSALayer.roots (126) 56 * MLDSAInverseLayer.roots 255 56) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_57 : (MLDSALayer.roots (126) 57 * MLDSAInverseLayer.roots 255 57) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_58 : (MLDSALayer.roots (126) 58 * MLDSAInverseLayer.roots 255 58) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_59 : (MLDSALayer.roots (126) 59 * MLDSAInverseLayer.roots 255 59) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_60 : (MLDSALayer.roots (126) 60 * MLDSAInverseLayer.roots 255 60) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_61 : (MLDSALayer.roots (126) 61 * MLDSAInverseLayer.roots 255 61) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_62 : (MLDSALayer.roots (126) 62 * MLDSAInverseLayer.roots 255 62) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_63 : (MLDSALayer.roots (126) 63 * MLDSAInverseLayer.roots 255 63) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_64 : (MLDSALayer.roots (126) 64 * MLDSAInverseLayer.roots 255 64) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_65 : (MLDSALayer.roots (126) 65 * MLDSAInverseLayer.roots 255 65) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_66 : (MLDSALayer.roots (126) 66 * MLDSAInverseLayer.roots 255 66) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_67 : (MLDSALayer.roots (126) 67 * MLDSAInverseLayer.roots 255 67) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_68 : (MLDSALayer.roots (126) 68 * MLDSAInverseLayer.roots 255 68) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_69 : (MLDSALayer.roots (126) 69 * MLDSAInverseLayer.roots 255 69) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_70 : (MLDSALayer.roots (126) 70 * MLDSAInverseLayer.roots 255 70) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_71 : (MLDSALayer.roots (126) 71 * MLDSAInverseLayer.roots 255 71) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_72 : (MLDSALayer.roots (126) 72 * MLDSAInverseLayer.roots 255 72) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_73 : (MLDSALayer.roots (126) 73 * MLDSAInverseLayer.roots 255 73) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_74 : (MLDSALayer.roots (126) 74 * MLDSAInverseLayer.roots 255 74) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_75 : (MLDSALayer.roots (126) 75 * MLDSAInverseLayer.roots 255 75) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_76 : (MLDSALayer.roots (126) 76 * MLDSAInverseLayer.roots 255 76) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_77 : (MLDSALayer.roots (126) 77 * MLDSAInverseLayer.roots 255 77) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_78 : (MLDSALayer.roots (126) 78 * MLDSAInverseLayer.roots 255 78) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_79 : (MLDSALayer.roots (126) 79 * MLDSAInverseLayer.roots 255 79) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_80 : (MLDSALayer.roots (126) 80 * MLDSAInverseLayer.roots 255 80) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_81 : (MLDSALayer.roots (126) 81 * MLDSAInverseLayer.roots 255 81) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_82 : (MLDSALayer.roots (126) 82 * MLDSAInverseLayer.roots 255 82) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_83 : (MLDSALayer.roots (126) 83 * MLDSAInverseLayer.roots 255 83) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_84 : (MLDSALayer.roots (126) 84 * MLDSAInverseLayer.roots 255 84) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_85 : (MLDSALayer.roots (126) 85 * MLDSAInverseLayer.roots 255 85) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_86 : (MLDSALayer.roots (126) 86 * MLDSAInverseLayer.roots 255 86) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_87 : (MLDSALayer.roots (126) 87 * MLDSAInverseLayer.roots 255 87) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_88 : (MLDSALayer.roots (126) 88 * MLDSAInverseLayer.roots 255 88) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_89 : (MLDSALayer.roots (126) 89 * MLDSAInverseLayer.roots 255 89) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_90 : (MLDSALayer.roots (126) 90 * MLDSAInverseLayer.roots 255 90) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_91 : (MLDSALayer.roots (126) 91 * MLDSAInverseLayer.roots 255 91) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_92 : (MLDSALayer.roots (126) 92 * MLDSAInverseLayer.roots 255 92) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_93 : (MLDSALayer.roots (126) 93 * MLDSAInverseLayer.roots 255 93) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_94 : (MLDSALayer.roots (126) 94 * MLDSAInverseLayer.roots 255 94) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_95 : (MLDSALayer.roots (126) 95 * MLDSAInverseLayer.roots 255 95) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_96 : (MLDSALayer.roots (126) 96 * MLDSAInverseLayer.roots 255 96) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_97 : (MLDSALayer.roots (126) 97 * MLDSAInverseLayer.roots 255 97) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_98 : (MLDSALayer.roots (126) 98 * MLDSAInverseLayer.roots 255 98) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_99 : (MLDSALayer.roots (126) 99 * MLDSAInverseLayer.roots 255 99) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_100 : (MLDSALayer.roots (126) 100 * MLDSAInverseLayer.roots 255 100) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_101 : (MLDSALayer.roots (126) 101 * MLDSAInverseLayer.roots 255 101) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_102 : (MLDSALayer.roots (126) 102 * MLDSAInverseLayer.roots 255 102) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_103 : (MLDSALayer.roots (126) 103 * MLDSAInverseLayer.roots 255 103) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_104 : (MLDSALayer.roots (126) 104 * MLDSAInverseLayer.roots 255 104) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_105 : (MLDSALayer.roots (126) 105 * MLDSAInverseLayer.roots 255 105) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_106 : (MLDSALayer.roots (126) 106 * MLDSAInverseLayer.roots 255 106) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_107 : (MLDSALayer.roots (126) 107 * MLDSAInverseLayer.roots 255 107) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_108 : (MLDSALayer.roots (126) 108 * MLDSAInverseLayer.roots 255 108) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_109 : (MLDSALayer.roots (126) 109 * MLDSAInverseLayer.roots 255 109) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_110 : (MLDSALayer.roots (126) 110 * MLDSAInverseLayer.roots 255 110) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_111 : (MLDSALayer.roots (126) 111 * MLDSAInverseLayer.roots 255 111) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_112 : (MLDSALayer.roots (126) 112 * MLDSAInverseLayer.roots 255 112) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_113 : (MLDSALayer.roots (126) 113 * MLDSAInverseLayer.roots 255 113) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_114 : (MLDSALayer.roots (126) 114 * MLDSAInverseLayer.roots 255 114) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_115 : (MLDSALayer.roots (126) 115 * MLDSAInverseLayer.roots 255 115) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_116 : (MLDSALayer.roots (126) 116 * MLDSAInverseLayer.roots 255 116) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_117 : (MLDSALayer.roots (126) 117 * MLDSAInverseLayer.roots 255 117) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_118 : (MLDSALayer.roots (126) 118 * MLDSAInverseLayer.roots 255 118) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_119 : (MLDSALayer.roots (126) 119 * MLDSAInverseLayer.roots 255 119) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_120 : (MLDSALayer.roots (126) 120 * MLDSAInverseLayer.roots 255 120) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_121 : (MLDSALayer.roots (126) 121 * MLDSAInverseLayer.roots 255 121) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_122 : (MLDSALayer.roots (126) 122 * MLDSAInverseLayer.roots 255 122) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_123 : (MLDSALayer.roots (126) 123 * MLDSAInverseLayer.roots 255 123) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_124 : (MLDSALayer.roots (126) 124 * MLDSAInverseLayer.roots 255 124) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_125 : (MLDSALayer.roots (126) 125 * MLDSAInverseLayer.roots 255 125) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_126 : (MLDSALayer.roots (126) 126 * MLDSAInverseLayer.roots 255 126) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_pair_127 : (MLDSALayer.roots (126) 127 * MLDSAInverseLayer.roots 255 127) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage0_finite :
  all (fun b => (MLDSALayer.roots (126) b * MLDSAInverseLayer.roots 255 b) %% 8380417 = 1) (iota_ 0 128).
proof.
rewrite (iotaS 0 127) 1:// /= stage0_pair_0 /=.
rewrite (iotaS 1 126) 1:// /= stage0_pair_1 /=.
rewrite (iotaS 2 125) 1:// /= stage0_pair_2 /=.
rewrite (iotaS 3 124) 1:// /= stage0_pair_3 /=.
rewrite (iotaS 4 123) 1:// /= stage0_pair_4 /=.
rewrite (iotaS 5 122) 1:// /= stage0_pair_5 /=.
rewrite (iotaS 6 121) 1:// /= stage0_pair_6 /=.
rewrite (iotaS 7 120) 1:// /= stage0_pair_7 /=.
rewrite (iotaS 8 119) 1:// /= stage0_pair_8 /=.
rewrite (iotaS 9 118) 1:// /= stage0_pair_9 /=.
rewrite (iotaS 10 117) 1:// /= stage0_pair_10 /=.
rewrite (iotaS 11 116) 1:// /= stage0_pair_11 /=.
rewrite (iotaS 12 115) 1:// /= stage0_pair_12 /=.
rewrite (iotaS 13 114) 1:// /= stage0_pair_13 /=.
rewrite (iotaS 14 113) 1:// /= stage0_pair_14 /=.
rewrite (iotaS 15 112) 1:// /= stage0_pair_15 /=.
rewrite (iotaS 16 111) 1:// /= stage0_pair_16 /=.
rewrite (iotaS 17 110) 1:// /= stage0_pair_17 /=.
rewrite (iotaS 18 109) 1:// /= stage0_pair_18 /=.
rewrite (iotaS 19 108) 1:// /= stage0_pair_19 /=.
rewrite (iotaS 20 107) 1:// /= stage0_pair_20 /=.
rewrite (iotaS 21 106) 1:// /= stage0_pair_21 /=.
rewrite (iotaS 22 105) 1:// /= stage0_pair_22 /=.
rewrite (iotaS 23 104) 1:// /= stage0_pair_23 /=.
rewrite (iotaS 24 103) 1:// /= stage0_pair_24 /=.
rewrite (iotaS 25 102) 1:// /= stage0_pair_25 /=.
rewrite (iotaS 26 101) 1:// /= stage0_pair_26 /=.
rewrite (iotaS 27 100) 1:// /= stage0_pair_27 /=.
rewrite (iotaS 28 99) 1:// /= stage0_pair_28 /=.
rewrite (iotaS 29 98) 1:// /= stage0_pair_29 /=.
rewrite (iotaS 30 97) 1:// /= stage0_pair_30 /=.
rewrite (iotaS 31 96) 1:// /= stage0_pair_31 /=.
rewrite (iotaS 32 95) 1:// /= stage0_pair_32 /=.
rewrite (iotaS 33 94) 1:// /= stage0_pair_33 /=.
rewrite (iotaS 34 93) 1:// /= stage0_pair_34 /=.
rewrite (iotaS 35 92) 1:// /= stage0_pair_35 /=.
rewrite (iotaS 36 91) 1:// /= stage0_pair_36 /=.
rewrite (iotaS 37 90) 1:// /= stage0_pair_37 /=.
rewrite (iotaS 38 89) 1:// /= stage0_pair_38 /=.
rewrite (iotaS 39 88) 1:// /= stage0_pair_39 /=.
rewrite (iotaS 40 87) 1:// /= stage0_pair_40 /=.
rewrite (iotaS 41 86) 1:// /= stage0_pair_41 /=.
rewrite (iotaS 42 85) 1:// /= stage0_pair_42 /=.
rewrite (iotaS 43 84) 1:// /= stage0_pair_43 /=.
rewrite (iotaS 44 83) 1:// /= stage0_pair_44 /=.
rewrite (iotaS 45 82) 1:// /= stage0_pair_45 /=.
rewrite (iotaS 46 81) 1:// /= stage0_pair_46 /=.
rewrite (iotaS 47 80) 1:// /= stage0_pair_47 /=.
rewrite (iotaS 48 79) 1:// /= stage0_pair_48 /=.
rewrite (iotaS 49 78) 1:// /= stage0_pair_49 /=.
rewrite (iotaS 50 77) 1:// /= stage0_pair_50 /=.
rewrite (iotaS 51 76) 1:// /= stage0_pair_51 /=.
rewrite (iotaS 52 75) 1:// /= stage0_pair_52 /=.
rewrite (iotaS 53 74) 1:// /= stage0_pair_53 /=.
rewrite (iotaS 54 73) 1:// /= stage0_pair_54 /=.
rewrite (iotaS 55 72) 1:// /= stage0_pair_55 /=.
rewrite (iotaS 56 71) 1:// /= stage0_pair_56 /=.
rewrite (iotaS 57 70) 1:// /= stage0_pair_57 /=.
rewrite (iotaS 58 69) 1:// /= stage0_pair_58 /=.
rewrite (iotaS 59 68) 1:// /= stage0_pair_59 /=.
rewrite (iotaS 60 67) 1:// /= stage0_pair_60 /=.
rewrite (iotaS 61 66) 1:// /= stage0_pair_61 /=.
rewrite (iotaS 62 65) 1:// /= stage0_pair_62 /=.
rewrite (iotaS 63 64) 1:// /= stage0_pair_63 /=.
rewrite (iotaS 64 63) 1:// /= stage0_pair_64 /=.
rewrite (iotaS 65 62) 1:// /= stage0_pair_65 /=.
rewrite (iotaS 66 61) 1:// /= stage0_pair_66 /=.
rewrite (iotaS 67 60) 1:// /= stage0_pair_67 /=.
rewrite (iotaS 68 59) 1:// /= stage0_pair_68 /=.
rewrite (iotaS 69 58) 1:// /= stage0_pair_69 /=.
rewrite (iotaS 70 57) 1:// /= stage0_pair_70 /=.
rewrite (iotaS 71 56) 1:// /= stage0_pair_71 /=.
rewrite (iotaS 72 55) 1:// /= stage0_pair_72 /=.
rewrite (iotaS 73 54) 1:// /= stage0_pair_73 /=.
rewrite (iotaS 74 53) 1:// /= stage0_pair_74 /=.
rewrite (iotaS 75 52) 1:// /= stage0_pair_75 /=.
rewrite (iotaS 76 51) 1:// /= stage0_pair_76 /=.
rewrite (iotaS 77 50) 1:// /= stage0_pair_77 /=.
rewrite (iotaS 78 49) 1:// /= stage0_pair_78 /=.
rewrite (iotaS 79 48) 1:// /= stage0_pair_79 /=.
rewrite (iotaS 80 47) 1:// /= stage0_pair_80 /=.
rewrite (iotaS 81 46) 1:// /= stage0_pair_81 /=.
rewrite (iotaS 82 45) 1:// /= stage0_pair_82 /=.
rewrite (iotaS 83 44) 1:// /= stage0_pair_83 /=.
rewrite (iotaS 84 43) 1:// /= stage0_pair_84 /=.
rewrite (iotaS 85 42) 1:// /= stage0_pair_85 /=.
rewrite (iotaS 86 41) 1:// /= stage0_pair_86 /=.
rewrite (iotaS 87 40) 1:// /= stage0_pair_87 /=.
rewrite (iotaS 88 39) 1:// /= stage0_pair_88 /=.
rewrite (iotaS 89 38) 1:// /= stage0_pair_89 /=.
rewrite (iotaS 90 37) 1:// /= stage0_pair_90 /=.
rewrite (iotaS 91 36) 1:// /= stage0_pair_91 /=.
rewrite (iotaS 92 35) 1:// /= stage0_pair_92 /=.
rewrite (iotaS 93 34) 1:// /= stage0_pair_93 /=.
rewrite (iotaS 94 33) 1:// /= stage0_pair_94 /=.
rewrite (iotaS 95 32) 1:// /= stage0_pair_95 /=.
rewrite (iotaS 96 31) 1:// /= stage0_pair_96 /=.
rewrite (iotaS 97 30) 1:// /= stage0_pair_97 /=.
rewrite (iotaS 98 29) 1:// /= stage0_pair_98 /=.
rewrite (iotaS 99 28) 1:// /= stage0_pair_99 /=.
rewrite (iotaS 100 27) 1:// /= stage0_pair_100 /=.
rewrite (iotaS 101 26) 1:// /= stage0_pair_101 /=.
rewrite (iotaS 102 25) 1:// /= stage0_pair_102 /=.
rewrite (iotaS 103 24) 1:// /= stage0_pair_103 /=.
rewrite (iotaS 104 23) 1:// /= stage0_pair_104 /=.
rewrite (iotaS 105 22) 1:// /= stage0_pair_105 /=.
rewrite (iotaS 106 21) 1:// /= stage0_pair_106 /=.
rewrite (iotaS 107 20) 1:// /= stage0_pair_107 /=.
rewrite (iotaS 108 19) 1:// /= stage0_pair_108 /=.
rewrite (iotaS 109 18) 1:// /= stage0_pair_109 /=.
rewrite (iotaS 110 17) 1:// /= stage0_pair_110 /=.
rewrite (iotaS 111 16) 1:// /= stage0_pair_111 /=.
rewrite (iotaS 112 15) 1:// /= stage0_pair_112 /=.
rewrite (iotaS 113 14) 1:// /= stage0_pair_113 /=.
rewrite (iotaS 114 13) 1:// /= stage0_pair_114 /=.
rewrite (iotaS 115 12) 1:// /= stage0_pair_115 /=.
rewrite (iotaS 116 11) 1:// /= stage0_pair_116 /=.
rewrite (iotaS 117 10) 1:// /= stage0_pair_117 /=.
rewrite (iotaS 118 9) 1:// /= stage0_pair_118 /=.
rewrite (iotaS 119 8) 1:// /= stage0_pair_119 /=.
rewrite (iotaS 120 7) 1:// /= stage0_pair_120 /=.
rewrite (iotaS 121 6) 1:// /= stage0_pair_121 /=.
rewrite (iotaS 122 5) 1:// /= stage0_pair_122 /=.
rewrite (iotaS 123 4) 1:// /= stage0_pair_123 /=.
rewrite (iotaS 124 3) 1:// /= stage0_pair_124 /=.
rewrite (iotaS 125 2) 1:// /= stage0_pair_125 /=.
rewrite (iotaS 126 1) 1:// /= stage0_pair_126 /=.
by rewrite iota1 /= stage0_pair_127.
qed.

lemma stage0_reciprocal (b:int) :
  0 <= b < 128 => (MLDSALayer.roots (126) b * MLDSAInverseLayer.roots 255 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage0_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
