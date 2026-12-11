(* Actual source-model reciprocal roots for inverse stage 3. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage3_pair_0 : (MLDSALayer.roots (14) 0 * MLDSAInverseLayer.roots 31 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_1 : (MLDSALayer.roots (14) 1 * MLDSAInverseLayer.roots 31 1) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_2 : (MLDSALayer.roots (14) 2 * MLDSAInverseLayer.roots 31 2) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_3 : (MLDSALayer.roots (14) 3 * MLDSAInverseLayer.roots 31 3) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_4 : (MLDSALayer.roots (14) 4 * MLDSAInverseLayer.roots 31 4) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_5 : (MLDSALayer.roots (14) 5 * MLDSAInverseLayer.roots 31 5) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_6 : (MLDSALayer.roots (14) 6 * MLDSAInverseLayer.roots 31 6) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_7 : (MLDSALayer.roots (14) 7 * MLDSAInverseLayer.roots 31 7) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_8 : (MLDSALayer.roots (14) 8 * MLDSAInverseLayer.roots 31 8) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_9 : (MLDSALayer.roots (14) 9 * MLDSAInverseLayer.roots 31 9) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_10 : (MLDSALayer.roots (14) 10 * MLDSAInverseLayer.roots 31 10) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_11 : (MLDSALayer.roots (14) 11 * MLDSAInverseLayer.roots 31 11) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_12 : (MLDSALayer.roots (14) 12 * MLDSAInverseLayer.roots 31 12) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_13 : (MLDSALayer.roots (14) 13 * MLDSAInverseLayer.roots 31 13) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_14 : (MLDSALayer.roots (14) 14 * MLDSAInverseLayer.roots 31 14) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_pair_15 : (MLDSALayer.roots (14) 15 * MLDSAInverseLayer.roots 31 15) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage3_finite :
  all (fun b => (MLDSALayer.roots (14) b * MLDSAInverseLayer.roots 31 b) %% 8380417 = 1) (iota_ 0 16).
proof.
rewrite (iotaS 0 15) 1:// /= stage3_pair_0 /=.
rewrite (iotaS 1 14) 1:// /= stage3_pair_1 /=.
rewrite (iotaS 2 13) 1:// /= stage3_pair_2 /=.
rewrite (iotaS 3 12) 1:// /= stage3_pair_3 /=.
rewrite (iotaS 4 11) 1:// /= stage3_pair_4 /=.
rewrite (iotaS 5 10) 1:// /= stage3_pair_5 /=.
rewrite (iotaS 6 9) 1:// /= stage3_pair_6 /=.
rewrite (iotaS 7 8) 1:// /= stage3_pair_7 /=.
rewrite (iotaS 8 7) 1:// /= stage3_pair_8 /=.
rewrite (iotaS 9 6) 1:// /= stage3_pair_9 /=.
rewrite (iotaS 10 5) 1:// /= stage3_pair_10 /=.
rewrite (iotaS 11 4) 1:// /= stage3_pair_11 /=.
rewrite (iotaS 12 3) 1:// /= stage3_pair_12 /=.
rewrite (iotaS 13 2) 1:// /= stage3_pair_13 /=.
rewrite (iotaS 14 1) 1:// /= stage3_pair_14 /=.
by rewrite iota1 /= stage3_pair_15.
qed.

lemma stage3_reciprocal (b:int) :
  0 <= b < 16 => (MLDSALayer.roots (14) b * MLDSAInverseLayer.roots 31 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage3_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
