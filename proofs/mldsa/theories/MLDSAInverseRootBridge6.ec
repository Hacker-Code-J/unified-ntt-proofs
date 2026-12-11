(* Actual source-model reciprocal roots for inverse stage 6. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage6_pair_0 : (MLDSALayer.roots (0) 0 * MLDSAInverseLayer.roots 3 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage6_pair_1 : (MLDSALayer.roots (0) 1 * MLDSAInverseLayer.roots 3 1) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage6_finite :
  all (fun b => (MLDSALayer.roots (0) b * MLDSAInverseLayer.roots 3 b) %% 8380417 = 1) (iota_ 0 2).
proof.
rewrite (iotaS 0 1) 1:// /= stage6_pair_0 /=.
by rewrite iota1 /= stage6_pair_1.
qed.

lemma stage6_reciprocal (b:int) :
  0 <= b < 2 => (MLDSALayer.roots (0) b * MLDSAInverseLayer.roots 3 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage6_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
