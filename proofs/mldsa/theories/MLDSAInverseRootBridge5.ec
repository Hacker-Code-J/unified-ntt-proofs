(* Actual source-model reciprocal roots for inverse stage 5. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage5_pair_0 : (MLDSALayer.roots (2) 0 * MLDSAInverseLayer.roots 7 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage5_pair_1 : (MLDSALayer.roots (2) 1 * MLDSAInverseLayer.roots 7 1) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage5_pair_2 : (MLDSALayer.roots (2) 2 * MLDSAInverseLayer.roots 7 2) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage5_pair_3 : (MLDSALayer.roots (2) 3 * MLDSAInverseLayer.roots 7 3) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage5_finite :
  all (fun b => (MLDSALayer.roots (2) b * MLDSAInverseLayer.roots 7 b) %% 8380417 = 1) (iota_ 0 4).
proof.
rewrite (iotaS 0 3) 1:// /= stage5_pair_0 /=.
rewrite (iotaS 1 2) 1:// /= stage5_pair_1 /=.
rewrite (iotaS 2 1) 1:// /= stage5_pair_2 /=.
by rewrite iota1 /= stage5_pair_3.
qed.

lemma stage5_reciprocal (b:int) :
  0 <= b < 4 => (MLDSALayer.roots (2) b * MLDSAInverseLayer.roots 7 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage5_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
