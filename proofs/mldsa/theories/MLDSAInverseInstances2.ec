(* Generated concrete inverse stage 2; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer2 with
  op input_limit <- 33521668.

lemma layer2_admissible : Layer2.admissible.
proof. by rewrite /Layer2.admissible /Layer2.output_limit /=. qed.

lemma layer2_twiddle_value_0 : W32.to_sint (twiddle 62) = -2797779.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_1 : W32.to_sint (twiddle 61) = 2071892.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_2 : W32.to_sint (twiddle 60) = -2556880.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_3 : W32.to_sint (twiddle 59) = 3900724.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_4 : W32.to_sint (twiddle 58) = 3881043.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_5 : W32.to_sint (twiddle 57) = 954230.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_6 : W32.to_sint (twiddle 56) = 531354.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_7 : W32.to_sint (twiddle 55) = 811944.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_8 : W32.to_sint (twiddle 54) = 3699596.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_9 : W32.to_sint (twiddle 53) = -1600420.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_10 : W32.to_sint (twiddle 52) = -2140649.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_11 : W32.to_sint (twiddle 51) = 3507263.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_12 : W32.to_sint (twiddle 50) = -3821735.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_13 : W32.to_sint (twiddle 49) = 3505694.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_14 : W32.to_sint (twiddle 48) = -1643818.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_15 : W32.to_sint (twiddle 47) = -1699267.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_16 : W32.to_sint (twiddle 46) = -539299.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_17 : W32.to_sint (twiddle 45) = 2348700.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_18 : W32.to_sint (twiddle 44) = -300467.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_19 : W32.to_sint (twiddle 43) = 3539968.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_20 : W32.to_sint (twiddle 42) = -2867647.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_21 : W32.to_sint (twiddle 41) = 3574422.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_22 : W32.to_sint (twiddle 40) = -3043716.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_23 : W32.to_sint (twiddle 39) = -3861115.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_24 : W32.to_sint (twiddle 38) = 3915439.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_25 : W32.to_sint (twiddle 37) = -2537516.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_26 : W32.to_sint (twiddle 36) = -3592148.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_27 : W32.to_sint (twiddle 35) = -1661693.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_28 : W32.to_sint (twiddle 34) = 3530437.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_29 : W32.to_sint (twiddle 33) = 3077325.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_30 : W32.to_sint (twiddle 32) = 95776.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_twiddle_value_31 : W32.to_sint (twiddle 31) = 2706023.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer2_twiddles : twiddles_valid 63 32.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer2_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer2_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer2_twiddle_value_2 /=.
case (b = 3) => E3.
+ by rewrite E3 /= layer2_twiddle_value_3 /=.
case (b = 4) => E4.
+ by rewrite E4 /= layer2_twiddle_value_4 /=.
case (b = 5) => E5.
+ by rewrite E5 /= layer2_twiddle_value_5 /=.
case (b = 6) => E6.
+ by rewrite E6 /= layer2_twiddle_value_6 /=.
case (b = 7) => E7.
+ by rewrite E7 /= layer2_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer2_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer2_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer2_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer2_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer2_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer2_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer2_twiddle_value_14 /=.
case (b = 15) => E15.
+ by rewrite E15 /= layer2_twiddle_value_15 /=.
case (b = 16) => E16.
+ by rewrite E16 /= layer2_twiddle_value_16 /=.
case (b = 17) => E17.
+ by rewrite E17 /= layer2_twiddle_value_17 /=.
case (b = 18) => E18.
+ by rewrite E18 /= layer2_twiddle_value_18 /=.
case (b = 19) => E19.
+ by rewrite E19 /= layer2_twiddle_value_19 /=.
case (b = 20) => E20.
+ by rewrite E20 /= layer2_twiddle_value_20 /=.
case (b = 21) => E21.
+ by rewrite E21 /= layer2_twiddle_value_21 /=.
case (b = 22) => E22.
+ by rewrite E22 /= layer2_twiddle_value_22 /=.
case (b = 23) => E23.
+ by rewrite E23 /= layer2_twiddle_value_23 /=.
case (b = 24) => E24.
+ by rewrite E24 /= layer2_twiddle_value_24 /=.
case (b = 25) => E25.
+ by rewrite E25 /= layer2_twiddle_value_25 /=.
case (b = 26) => E26.
+ by rewrite E26 /= layer2_twiddle_value_26 /=.
case (b = 27) => E27.
+ by rewrite E27 /= layer2_twiddle_value_27 /=.
case (b = 28) => E28.
+ by rewrite E28 /= layer2_twiddle_value_28 /=.
case (b = 29) => E29.
+ by rewrite E29 /= layer2_twiddle_value_29 /=.
case (b = 30) => E30.
+ by rewrite E30 /= layer2_twiddle_value_30 /=.
have -> : b = 31 by smt().
by rewrite /= layer2_twiddle_value_31 /=.
qed.

lemma layer2_functional (ap:BArray1024.t) :
  Layer2.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 63 /\ lAYER=2 ==>
    Layer2.Shared.stage ap res.`1 4 32 (MLDSAInverseLayer.roots 63) /\
    Layer2.output_bound res.`1 /\ res.`2=W64.of_int 31].
proof.
move=> Hi.
have H := Layer2.layer_functional ap 2 4 32 63
  layer2_admissible _ _ _ _ _ _ layer2_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer2_total (ap:BArray1024.t) :
  Layer2.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 63 /\ lAYER=2 ==>
    Layer2.Shared.stage ap res.`1 4 32 (MLDSAInverseLayer.roots 63) /\
    Layer2.output_bound res.`1 /\ res.`2=W64.of_int 31] = 1%r.
proof.
move=> Hi.
have H := Layer2.layer_total ap 2 4 32 63
  layer2_admissible _ _ _ _ _ _ layer2_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer2_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 63 /\ lAYER=2 /\ Layer2.input_bound ap ==>
    Layer2.Shared.stage ap res.`1 4 32 (MLDSAInverseLayer.roots 63) /\
    Layer2.output_bound res.`1 /\ res.`2=W64.of_int 31].
proof.
case (Layer2.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer2_functional ap Hi) => /#.
qed.
