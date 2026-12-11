(* Generated concrete inverse stage 4; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer4 with
  op input_limit <- 134086672.

lemma layer4_admissible : Layer4.admissible.
proof. by rewrite /Layer4.admissible /Layer4.output_limit /=. qed.

lemma layer4_twiddle_value_0 : W32.to_sint (twiddle 14) = 2680103.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_1 : W32.to_sint (twiddle 13) = 3111497.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_2 : W32.to_sint (twiddle 12) = -2884855.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_3 : W32.to_sint (twiddle 11) = 3119733.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_4 : W32.to_sint (twiddle 10) = -2091905.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_5 : W32.to_sint (twiddle 9) = -359251.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_6 : W32.to_sint (twiddle 8) = 2353451.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_twiddle_value_7 : W32.to_sint (twiddle 7) = 1826347.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer4_twiddles : twiddles_valid 15 8.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer4_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer4_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer4_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer4_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer4_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer4_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer4_twiddle_value_6 /=.
have -> : b = 7 by smt().
by rewrite /= layer4_twiddle_value_7 /=.
qed.

lemma layer4_functional (ap:BArray1024.t) :
  Layer4.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 15 /\ lAYER=4 ==>
    Layer4.Shared.stage ap res.`1 16 8 (MLDSAInverseLayer.roots 15) /\
    Layer4.output_bound res.`1 /\ res.`2=W64.of_int 7].
proof.
move=> Hi.
have H := Layer4.layer_functional ap 4 16 8 15
  layer4_admissible _ _ _ _ _ _ layer4_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer4_total (ap:BArray1024.t) :
  Layer4.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 15 /\ lAYER=4 ==>
    Layer4.Shared.stage ap res.`1 16 8 (MLDSAInverseLayer.roots 15) /\
    Layer4.output_bound res.`1 /\ res.`2=W64.of_int 7] = 1%r.
proof.
move=> Hi.
have H := Layer4.layer_total ap 4 16 8 15
  layer4_admissible _ _ _ _ _ _ layer4_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer4_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 15 /\ lAYER=4 /\ Layer4.input_bound ap ==>
    Layer4.Shared.stage ap res.`1 16 8 (MLDSAInverseLayer.roots 15) /\
    Layer4.output_bound res.`1 /\ res.`2=W64.of_int 7].
proof.
case (Layer4.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer4_functional ap Hi) => /#.
qed.
