(* Actual source-model reciprocal roots for inverse stage 7. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
require MLDSALayer MLDSAInverseLayer.

lemma stage7_pair_0 : (MLDSALayer.roots (-1) 0 * MLDSAInverseLayer.roots 1 0) %% 8380417 = 1.
proof.
rewrite /MLDSALayer.roots /MLDSAInverseLayer.roots
  /MLDSALayer.decode /MLDSAInverseLayer.decode /MLDSAArithmetic.decode
  /MLDSALayer.twiddle /MLDSAInverseLayer.twiddle
  /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  !BArray1024.get32_of_list32 1:// 1:// /=.
by rewrite !W32.of_sintK /W32.smod /=.
qed.

lemma stage7_finite :
  all (fun b => (MLDSALayer.roots (-1) b * MLDSAInverseLayer.roots 1 b) %% 8380417 = 1) (iota_ 0 1).
proof.
by rewrite iota1 /= stage7_pair_0.
qed.

lemma stage7_reciprocal (b:int) :
  0 <= b < 1 => (MLDSALayer.roots (-1) b * MLDSAInverseLayer.roots 1 b) %% 8380417 = 1.
proof.
move=> Hb; have H := stage7_finite.
rewrite allP in H; apply H.
by rewrite mema_iota /=.
qed.
