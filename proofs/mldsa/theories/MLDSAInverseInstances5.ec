(* Generated concrete inverse stage 5; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer5 with
  op input_limit <- 268173344.

lemma layer5_admissible : Layer5.admissible.
proof. by rewrite /Layer5.admissible /Layer5.output_limit /=. qed.

lemma layer5_twiddle_value_0 : W32.to_sint (twiddle 6) = 466468.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_twiddle_value_1 : W32.to_sint (twiddle 5) = -876248.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_twiddle_value_2 : W32.to_sint (twiddle 4) = -777960.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer5_twiddle_value_3 : W32.to_sint (twiddle 3) = 237124.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer5_twiddles : twiddles_valid 7 4.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer5_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer5_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer5_twiddle_value_2 /=.
have -> : b = 3 by smt().
by rewrite /= layer5_twiddle_value_3 /=.
qed.

lemma layer5_functional (ap:BArray1024.t) :
  Layer5.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 7 /\ lAYER=5 ==>
    Layer5.Shared.stage ap res.`1 32 4 (MLDSAInverseLayer.roots 7) /\
    Layer5.output_bound res.`1 /\ res.`2=W64.of_int 3].
proof.
move=> Hi.
have H := Layer5.layer_functional ap 5 32 4 7
  layer5_admissible _ _ _ _ _ _ layer5_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer5_total (ap:BArray1024.t) :
  Layer5.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 7 /\ lAYER=5 ==>
    Layer5.Shared.stage ap res.`1 32 4 (MLDSAInverseLayer.roots 7) /\
    Layer5.output_bound res.`1 /\ res.`2=W64.of_int 3] = 1%r.
proof.
move=> Hi.
have H := Layer5.layer_total ap 5 32 4 7
  layer5_admissible _ _ _ _ _ _ layer5_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer5_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 7 /\ lAYER=5 /\ Layer5.input_bound ap ==>
    Layer5.Shared.stage ap res.`1 32 4 (MLDSAInverseLayer.roots 7) /\
    Layer5.output_bound res.`1 /\ res.`2=W64.of_int 3].
proof.
case (Layer5.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer5_functional ap Hi) => /#.
qed.
