(* Actual source-model reciprocal roots for inverse stage 1. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage1_pair_0 : (MLDSALayer.roots (62) 0 * MLDSAInverseLayer.roots 127 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_1 : (MLDSALayer.roots (62) 1 * MLDSAInverseLayer.roots 127 1) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_2 : (MLDSALayer.roots (62) 2 * MLDSAInverseLayer.roots 127 2) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_3 : (MLDSALayer.roots (62) 3 * MLDSAInverseLayer.roots 127 3) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_4 : (MLDSALayer.roots (62) 4 * MLDSAInverseLayer.roots 127 4) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_5 : (MLDSALayer.roots (62) 5 * MLDSAInverseLayer.roots 127 5) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_6 : (MLDSALayer.roots (62) 6 * MLDSAInverseLayer.roots 127 6) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_7 : (MLDSALayer.roots (62) 7 * MLDSAInverseLayer.roots 127 7) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_8 : (MLDSALayer.roots (62) 8 * MLDSAInverseLayer.roots 127 8) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_9 : (MLDSALayer.roots (62) 9 * MLDSAInverseLayer.roots 127 9) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_10 : (MLDSALayer.roots (62) 10 * MLDSAInverseLayer.roots 127 10) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_11 : (MLDSALayer.roots (62) 11 * MLDSAInverseLayer.roots 127 11) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_12 : (MLDSALayer.roots (62) 12 * MLDSAInverseLayer.roots 127 12) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_13 : (MLDSALayer.roots (62) 13 * MLDSAInverseLayer.roots 127 13) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_14 : (MLDSALayer.roots (62) 14 * MLDSAInverseLayer.roots 127 14) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_15 : (MLDSALayer.roots (62) 15 * MLDSAInverseLayer.roots 127 15) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_16 : (MLDSALayer.roots (62) 16 * MLDSAInverseLayer.roots 127 16) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_17 : (MLDSALayer.roots (62) 17 * MLDSAInverseLayer.roots 127 17) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_18 : (MLDSALayer.roots (62) 18 * MLDSAInverseLayer.roots 127 18) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_19 : (MLDSALayer.roots (62) 19 * MLDSAInverseLayer.roots 127 19) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_20 : (MLDSALayer.roots (62) 20 * MLDSAInverseLayer.roots 127 20) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_21 : (MLDSALayer.roots (62) 21 * MLDSAInverseLayer.roots 127 21) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_22 : (MLDSALayer.roots (62) 22 * MLDSAInverseLayer.roots 127 22) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_23 : (MLDSALayer.roots (62) 23 * MLDSAInverseLayer.roots 127 23) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_24 : (MLDSALayer.roots (62) 24 * MLDSAInverseLayer.roots 127 24) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_25 : (MLDSALayer.roots (62) 25 * MLDSAInverseLayer.roots 127 25) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_26 : (MLDSALayer.roots (62) 26 * MLDSAInverseLayer.roots 127 26) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_27 : (MLDSALayer.roots (62) 27 * MLDSAInverseLayer.roots 127 27) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_28 : (MLDSALayer.roots (62) 28 * MLDSAInverseLayer.roots 127 28) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_29 : (MLDSALayer.roots (62) 29 * MLDSAInverseLayer.roots 127 29) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_30 : (MLDSALayer.roots (62) 30 * MLDSAInverseLayer.roots 127 30) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_31 : (MLDSALayer.roots (62) 31 * MLDSAInverseLayer.roots 127 31) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_32 : (MLDSALayer.roots (62) 32 * MLDSAInverseLayer.roots 127 32) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_33 : (MLDSALayer.roots (62) 33 * MLDSAInverseLayer.roots 127 33) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_34 : (MLDSALayer.roots (62) 34 * MLDSAInverseLayer.roots 127 34) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_35 : (MLDSALayer.roots (62) 35 * MLDSAInverseLayer.roots 127 35) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_36 : (MLDSALayer.roots (62) 36 * MLDSAInverseLayer.roots 127 36) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_37 : (MLDSALayer.roots (62) 37 * MLDSAInverseLayer.roots 127 37) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_38 : (MLDSALayer.roots (62) 38 * MLDSAInverseLayer.roots 127 38) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_39 : (MLDSALayer.roots (62) 39 * MLDSAInverseLayer.roots 127 39) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_40 : (MLDSALayer.roots (62) 40 * MLDSAInverseLayer.roots 127 40) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_41 : (MLDSALayer.roots (62) 41 * MLDSAInverseLayer.roots 127 41) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_42 : (MLDSALayer.roots (62) 42 * MLDSAInverseLayer.roots 127 42) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_43 : (MLDSALayer.roots (62) 43 * MLDSAInverseLayer.roots 127 43) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_44 : (MLDSALayer.roots (62) 44 * MLDSAInverseLayer.roots 127 44) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_45 : (MLDSALayer.roots (62) 45 * MLDSAInverseLayer.roots 127 45) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_46 : (MLDSALayer.roots (62) 46 * MLDSAInverseLayer.roots 127 46) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_47 : (MLDSALayer.roots (62) 47 * MLDSAInverseLayer.roots 127 47) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_48 : (MLDSALayer.roots (62) 48 * MLDSAInverseLayer.roots 127 48) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_49 : (MLDSALayer.roots (62) 49 * MLDSAInverseLayer.roots 127 49) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_50 : (MLDSALayer.roots (62) 50 * MLDSAInverseLayer.roots 127 50) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_51 : (MLDSALayer.roots (62) 51 * MLDSAInverseLayer.roots 127 51) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_52 : (MLDSALayer.roots (62) 52 * MLDSAInverseLayer.roots 127 52) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_53 : (MLDSALayer.roots (62) 53 * MLDSAInverseLayer.roots 127 53) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_54 : (MLDSALayer.roots (62) 54 * MLDSAInverseLayer.roots 127 54) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_55 : (MLDSALayer.roots (62) 55 * MLDSAInverseLayer.roots 127 55) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_56 : (MLDSALayer.roots (62) 56 * MLDSAInverseLayer.roots 127 56) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_57 : (MLDSALayer.roots (62) 57 * MLDSAInverseLayer.roots 127 57) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_58 : (MLDSALayer.roots (62) 58 * MLDSAInverseLayer.roots 127 58) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_59 : (MLDSALayer.roots (62) 59 * MLDSAInverseLayer.roots 127 59) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_60 : (MLDSALayer.roots (62) 60 * MLDSAInverseLayer.roots 127 60) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_61 : (MLDSALayer.roots (62) 61 * MLDSAInverseLayer.roots 127 61) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_62 : (MLDSALayer.roots (62) 62 * MLDSAInverseLayer.roots 127 62) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_pair_63 : (MLDSALayer.roots (62) 63 * MLDSAInverseLayer.roots 127 63) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage1_finite :
  all (fun b => (MLDSALayer.roots (62) b * MLDSAInverseLayer.roots 127 b) %% 8380417 = 1) (iota_ 0 64).
proof.
rewrite (iotaS 0 63) 1:// /= stage1_pair_0 /=.
rewrite (iotaS 1 62) 1:// /= stage1_pair_1 /=.
rewrite (iotaS 2 61) 1:// /= stage1_pair_2 /=.
rewrite (iotaS 3 60) 1:// /= stage1_pair_3 /=.
rewrite (iotaS 4 59) 1:// /= stage1_pair_4 /=.
rewrite (iotaS 5 58) 1:// /= stage1_pair_5 /=.
rewrite (iotaS 6 57) 1:// /= stage1_pair_6 /=.
rewrite (iotaS 7 56) 1:// /= stage1_pair_7 /=.
rewrite (iotaS 8 55) 1:// /= stage1_pair_8 /=.
rewrite (iotaS 9 54) 1:// /= stage1_pair_9 /=.
rewrite (iotaS 10 53) 1:// /= stage1_pair_10 /=.
rewrite (iotaS 11 52) 1:// /= stage1_pair_11 /=.
rewrite (iotaS 12 51) 1:// /= stage1_pair_12 /=.
rewrite (iotaS 13 50) 1:// /= stage1_pair_13 /=.
rewrite (iotaS 14 49) 1:// /= stage1_pair_14 /=.
rewrite (iotaS 15 48) 1:// /= stage1_pair_15 /=.
rewrite (iotaS 16 47) 1:// /= stage1_pair_16 /=.
rewrite (iotaS 17 46) 1:// /= stage1_pair_17 /=.
rewrite (iotaS 18 45) 1:// /= stage1_pair_18 /=.
rewrite (iotaS 19 44) 1:// /= stage1_pair_19 /=.
rewrite (iotaS 20 43) 1:// /= stage1_pair_20 /=.
rewrite (iotaS 21 42) 1:// /= stage1_pair_21 /=.
rewrite (iotaS 22 41) 1:// /= stage1_pair_22 /=.
rewrite (iotaS 23 40) 1:// /= stage1_pair_23 /=.
rewrite (iotaS 24 39) 1:// /= stage1_pair_24 /=.
rewrite (iotaS 25 38) 1:// /= stage1_pair_25 /=.
rewrite (iotaS 26 37) 1:// /= stage1_pair_26 /=.
rewrite (iotaS 27 36) 1:// /= stage1_pair_27 /=.
rewrite (iotaS 28 35) 1:// /= stage1_pair_28 /=.
rewrite (iotaS 29 34) 1:// /= stage1_pair_29 /=.
rewrite (iotaS 30 33) 1:// /= stage1_pair_30 /=.
rewrite (iotaS 31 32) 1:// /= stage1_pair_31 /=.
rewrite (iotaS 32 31) 1:// /= stage1_pair_32 /=.
rewrite (iotaS 33 30) 1:// /= stage1_pair_33 /=.
rewrite (iotaS 34 29) 1:// /= stage1_pair_34 /=.
rewrite (iotaS 35 28) 1:// /= stage1_pair_35 /=.
rewrite (iotaS 36 27) 1:// /= stage1_pair_36 /=.
rewrite (iotaS 37 26) 1:// /= stage1_pair_37 /=.
rewrite (iotaS 38 25) 1:// /= stage1_pair_38 /=.
rewrite (iotaS 39 24) 1:// /= stage1_pair_39 /=.
rewrite (iotaS 40 23) 1:// /= stage1_pair_40 /=.
rewrite (iotaS 41 22) 1:// /= stage1_pair_41 /=.
rewrite (iotaS 42 21) 1:// /= stage1_pair_42 /=.
rewrite (iotaS 43 20) 1:// /= stage1_pair_43 /=.
rewrite (iotaS 44 19) 1:// /= stage1_pair_44 /=.
rewrite (iotaS 45 18) 1:// /= stage1_pair_45 /=.
rewrite (iotaS 46 17) 1:// /= stage1_pair_46 /=.
rewrite (iotaS 47 16) 1:// /= stage1_pair_47 /=.
rewrite (iotaS 48 15) 1:// /= stage1_pair_48 /=.
rewrite (iotaS 49 14) 1:// /= stage1_pair_49 /=.
rewrite (iotaS 50 13) 1:// /= stage1_pair_50 /=.
rewrite (iotaS 51 12) 1:// /= stage1_pair_51 /=.
rewrite (iotaS 52 11) 1:// /= stage1_pair_52 /=.
rewrite (iotaS 53 10) 1:// /= stage1_pair_53 /=.
rewrite (iotaS 54 9) 1:// /= stage1_pair_54 /=.
rewrite (iotaS 55 8) 1:// /= stage1_pair_55 /=.
rewrite (iotaS 56 7) 1:// /= stage1_pair_56 /=.
rewrite (iotaS 57 6) 1:// /= stage1_pair_57 /=.
rewrite (iotaS 58 5) 1:// /= stage1_pair_58 /=.
rewrite (iotaS 59 4) 1:// /= stage1_pair_59 /=.
rewrite (iotaS 60 3) 1:// /= stage1_pair_60 /=.
rewrite (iotaS 61 2) 1:// /= stage1_pair_61 /=.
rewrite (iotaS 62 1) 1:// /= stage1_pair_62 /=.
by rewrite iota1 /= stage1_pair_63.
qed.

lemma stage1_reciprocal (b:int) :
  0 <= b < 64 => (MLDSALayer.roots (62) b * MLDSAInverseLayer.roots 127 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage1_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
