(* Actual source-model reciprocal roots for inverse stage 2. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage2_pair_0 : (MLDSALayer.roots (30) 0 * MLDSAInverseLayer.roots 63 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_1 : (MLDSALayer.roots (30) 1 * MLDSAInverseLayer.roots 63 1) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_2 : (MLDSALayer.roots (30) 2 * MLDSAInverseLayer.roots 63 2) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_3 : (MLDSALayer.roots (30) 3 * MLDSAInverseLayer.roots 63 3) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_4 : (MLDSALayer.roots (30) 4 * MLDSAInverseLayer.roots 63 4) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_5 : (MLDSALayer.roots (30) 5 * MLDSAInverseLayer.roots 63 5) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_6 : (MLDSALayer.roots (30) 6 * MLDSAInverseLayer.roots 63 6) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_7 : (MLDSALayer.roots (30) 7 * MLDSAInverseLayer.roots 63 7) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_8 : (MLDSALayer.roots (30) 8 * MLDSAInverseLayer.roots 63 8) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_9 : (MLDSALayer.roots (30) 9 * MLDSAInverseLayer.roots 63 9) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_10 : (MLDSALayer.roots (30) 10 * MLDSAInverseLayer.roots 63 10) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_11 : (MLDSALayer.roots (30) 11 * MLDSAInverseLayer.roots 63 11) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_12 : (MLDSALayer.roots (30) 12 * MLDSAInverseLayer.roots 63 12) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_13 : (MLDSALayer.roots (30) 13 * MLDSAInverseLayer.roots 63 13) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_14 : (MLDSALayer.roots (30) 14 * MLDSAInverseLayer.roots 63 14) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_15 : (MLDSALayer.roots (30) 15 * MLDSAInverseLayer.roots 63 15) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_16 : (MLDSALayer.roots (30) 16 * MLDSAInverseLayer.roots 63 16) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_17 : (MLDSALayer.roots (30) 17 * MLDSAInverseLayer.roots 63 17) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_18 : (MLDSALayer.roots (30) 18 * MLDSAInverseLayer.roots 63 18) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_19 : (MLDSALayer.roots (30) 19 * MLDSAInverseLayer.roots 63 19) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_20 : (MLDSALayer.roots (30) 20 * MLDSAInverseLayer.roots 63 20) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_21 : (MLDSALayer.roots (30) 21 * MLDSAInverseLayer.roots 63 21) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_22 : (MLDSALayer.roots (30) 22 * MLDSAInverseLayer.roots 63 22) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_23 : (MLDSALayer.roots (30) 23 * MLDSAInverseLayer.roots 63 23) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_24 : (MLDSALayer.roots (30) 24 * MLDSAInverseLayer.roots 63 24) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_25 : (MLDSALayer.roots (30) 25 * MLDSAInverseLayer.roots 63 25) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_26 : (MLDSALayer.roots (30) 26 * MLDSAInverseLayer.roots 63 26) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_27 : (MLDSALayer.roots (30) 27 * MLDSAInverseLayer.roots 63 27) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_28 : (MLDSALayer.roots (30) 28 * MLDSAInverseLayer.roots 63 28) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_29 : (MLDSALayer.roots (30) 29 * MLDSAInverseLayer.roots 63 29) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_30 : (MLDSALayer.roots (30) 30 * MLDSAInverseLayer.roots 63 30) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_pair_31 : (MLDSALayer.roots (30) 31 * MLDSAInverseLayer.roots 63 31) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage2_finite :
  all (fun b => (MLDSALayer.roots (30) b * MLDSAInverseLayer.roots 63 b) %% 8380417 = 1) (iota_ 0 32).
proof.
rewrite (iotaS 0 31) 1:// /= stage2_pair_0 /=.
rewrite (iotaS 1 30) 1:// /= stage2_pair_1 /=.
rewrite (iotaS 2 29) 1:// /= stage2_pair_2 /=.
rewrite (iotaS 3 28) 1:// /= stage2_pair_3 /=.
rewrite (iotaS 4 27) 1:// /= stage2_pair_4 /=.
rewrite (iotaS 5 26) 1:// /= stage2_pair_5 /=.
rewrite (iotaS 6 25) 1:// /= stage2_pair_6 /=.
rewrite (iotaS 7 24) 1:// /= stage2_pair_7 /=.
rewrite (iotaS 8 23) 1:// /= stage2_pair_8 /=.
rewrite (iotaS 9 22) 1:// /= stage2_pair_9 /=.
rewrite (iotaS 10 21) 1:// /= stage2_pair_10 /=.
rewrite (iotaS 11 20) 1:// /= stage2_pair_11 /=.
rewrite (iotaS 12 19) 1:// /= stage2_pair_12 /=.
rewrite (iotaS 13 18) 1:// /= stage2_pair_13 /=.
rewrite (iotaS 14 17) 1:// /= stage2_pair_14 /=.
rewrite (iotaS 15 16) 1:// /= stage2_pair_15 /=.
rewrite (iotaS 16 15) 1:// /= stage2_pair_16 /=.
rewrite (iotaS 17 14) 1:// /= stage2_pair_17 /=.
rewrite (iotaS 18 13) 1:// /= stage2_pair_18 /=.
rewrite (iotaS 19 12) 1:// /= stage2_pair_19 /=.
rewrite (iotaS 20 11) 1:// /= stage2_pair_20 /=.
rewrite (iotaS 21 10) 1:// /= stage2_pair_21 /=.
rewrite (iotaS 22 9) 1:// /= stage2_pair_22 /=.
rewrite (iotaS 23 8) 1:// /= stage2_pair_23 /=.
rewrite (iotaS 24 7) 1:// /= stage2_pair_24 /=.
rewrite (iotaS 25 6) 1:// /= stage2_pair_25 /=.
rewrite (iotaS 26 5) 1:// /= stage2_pair_26 /=.
rewrite (iotaS 27 4) 1:// /= stage2_pair_27 /=.
rewrite (iotaS 28 3) 1:// /= stage2_pair_28 /=.
rewrite (iotaS 29 2) 1:// /= stage2_pair_29 /=.
rewrite (iotaS 30 1) 1:// /= stage2_pair_30 /=.
by rewrite iota1 /= stage2_pair_31.
qed.

lemma stage2_reciprocal (b:int) :
  0 <= b < 32 => (MLDSALayer.roots (30) b * MLDSAInverseLayer.roots 63 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage2_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
