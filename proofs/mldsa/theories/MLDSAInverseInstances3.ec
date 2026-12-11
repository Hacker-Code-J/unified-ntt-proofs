(* Generated concrete inverse stage 3; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer3 with
  op input_limit <- 67043336.

lemma layer3_admissible : Layer3.admissible.
proof. by rewrite /Layer3.admissible /Layer3.output_limit /=. qed.

lemma layer3_twiddle_value_0 : W32.to_sint (twiddle 30) = 280005.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_1 : W32.to_sint (twiddle 29) = 4010497.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_2 : W32.to_sint (twiddle 28) = -19422.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_3 : W32.to_sint (twiddle 27) = 1757237.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_4 : W32.to_sint (twiddle 26) = -3277672.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_5 : W32.to_sint (twiddle 25) = -1399561.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_6 : W32.to_sint (twiddle 24) = -3859737.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_7 : W32.to_sint (twiddle 23) = -2118186.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_8 : W32.to_sint (twiddle 22) = -2108549.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_9 : W32.to_sint (twiddle 21) = 2619752.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_10 : W32.to_sint (twiddle 20) = -1119584.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_11 : W32.to_sint (twiddle 19) = -549488.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_12 : W32.to_sint (twiddle 18) = 3585928.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_13 : W32.to_sint (twiddle 17) = -1079900.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_14 : W32.to_sint (twiddle 16) = 1024112.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_twiddle_value_15 : W32.to_sint (twiddle 15) = 2725464.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer3_twiddles : twiddles_valid 31 16.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer3_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer3_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer3_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer3_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer3_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer3_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer3_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer3_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer3_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer3_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer3_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer3_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer3_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer3_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer3_twiddle_value_14 /=.
have -> : b = 15 by smt().
by rewrite /= layer3_twiddle_value_15 /=.
qed.

lemma layer3_functional (ap:BArray1024.t) :
  Layer3.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 31 /\ lAYER=3 ==>
    Layer3.Shared.stage ap res.`1 8 16 (MLDSAInverseLayer.roots 31) /\
    Layer3.output_bound res.`1 /\ res.`2=W64.of_int 15].
proof.
move=> Hi.
have H := Layer3.layer_functional ap 3 8 16 31
  layer3_admissible _ _ _ _ _ _ layer3_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer3_total (ap:BArray1024.t) :
  Layer3.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 31 /\ lAYER=3 ==>
    Layer3.Shared.stage ap res.`1 8 16 (MLDSAInverseLayer.roots 31) /\
    Layer3.output_bound res.`1 /\ res.`2=W64.of_int 15] = 1%r.
proof.
move=> Hi.
have H := Layer3.layer_total ap 3 8 16 31
  layer3_admissible _ _ _ _ _ _ layer3_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer3_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 31 /\ lAYER=3 /\ Layer3.input_bound ap ==>
    Layer3.Shared.stage ap res.`1 8 16 (MLDSAInverseLayer.roots 31) /\
    Layer3.output_bound res.`1 /\ res.`2=W64.of_int 15].
proof.
case (Layer3.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer3_functional ap Hi) => /#.
qed.
