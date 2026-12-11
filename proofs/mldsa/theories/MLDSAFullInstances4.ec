(* Generated scalar instance 4; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer4 with
  op input_limit <- 41910276,
  op output_limit <- 50290693.
lemma layer4_admissible : Layer4.admissible.
proof. by rewrite /Layer4.admissible /=. qed.

lemma layer4_twiddle_value_0 : W32.to_sint (twiddle 15) = 2725464.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_0 : roots (14) 0 = 5010068.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_0 /=. qed.
lemma layer4_root_spec_0 : roots (14) 0 = root_spec 16.
proof. rewrite layer4_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_1 : W32.to_sint (twiddle 16) = 1024112.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_1 : roots (14) 1 = 4317364.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_1 /=. qed.
lemma layer4_root_spec_1 : roots (14) 1 = root_spec 17.
proof. rewrite layer4_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_2 : W32.to_sint (twiddle 17) = -1079900.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_2 : roots (14) 2 = 2663378.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_2 /=. qed.
lemma layer4_root_spec_2 : roots (14) 2 = root_spec 18.
proof. rewrite layer4_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_3 : W32.to_sint (twiddle 18) = 3585928.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_3 : roots (14) 3 = 6705802.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_3 /=. qed.
lemma layer4_root_spec_3 : roots (14) 3 = root_spec 19.
proof. rewrite layer4_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_4 : W32.to_sint (twiddle 19) = -549488.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_4 : roots (14) 4 = 4855975.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_4 /=. qed.
lemma layer4_root_spec_4 : roots (14) 4 = root_spec 20.
proof. rewrite layer4_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_5 : W32.to_sint (twiddle 20) = -1119584.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_5 : roots (14) 5 = 7946292.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_5 /=. qed.
lemma layer4_root_spec_5 : roots (14) 5 = root_spec 21.
proof. rewrite layer4_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_6 : W32.to_sint (twiddle 21) = 2619752.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_6 : roots (14) 6 = 676590.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_6 /=. qed.
lemma layer4_root_spec_6 : roots (14) 6 = root_spec 22.
proof. rewrite layer4_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_7 : W32.to_sint (twiddle 22) = -2108549.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_7 : roots (14) 7 = 7044481.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_7 /=. qed.
lemma layer4_root_spec_7 : roots (14) 7 = root_spec 23.
proof. rewrite layer4_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_8 : W32.to_sint (twiddle 23) = -2118186.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_8 : roots (14) 8 = 5152541.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_8 /=. qed.
lemma layer4_root_spec_8 : roots (14) 8 = root_spec 24.
proof. rewrite layer4_root_8 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_9 : W32.to_sint (twiddle 24) = -3859737.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_9 : roots (14) 9 = 1714295.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_9 /=. qed.
lemma layer4_root_spec_9 : roots (14) 9 = root_spec 25.
proof. rewrite layer4_root_9 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_10 : W32.to_sint (twiddle 25) = -1399561.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_10 : roots (14) 10 = 2453983.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_10 /=. qed.
lemma layer4_root_spec_10 : roots (14) 10 = root_spec 26.
proof. rewrite layer4_root_10 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_11 : W32.to_sint (twiddle 26) = -3277672.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_11 : roots (14) 11 = 1460718.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_11 /=. qed.
lemma layer4_root_spec_11 : roots (14) 11 = root_spec 27.
proof. rewrite layer4_root_11 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_12 : W32.to_sint (twiddle 27) = 1757237.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_12 : roots (14) 12 = 7737789.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_12 /=. qed.
lemma layer4_root_spec_12 : roots (14) 12 = root_spec 28.
proof. rewrite layer4_root_12 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_13 : W32.to_sint (twiddle 28) = -19422.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_13 : roots (14) 13 = 4795319.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_13 /=. qed.
lemma layer4_root_spec_13 : roots (14) 13 = root_spec 29.
proof. rewrite layer4_root_13 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_14 : W32.to_sint (twiddle 29) = 4010497.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_14 : roots (14) 14 = 2815639.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_14 /=. qed.
lemma layer4_root_spec_14 : roots (14) 14 = root_spec 30.
proof. rewrite layer4_root_14 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddle_value_15 : W32.to_sint (twiddle 30) = 280005.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer4_root_15 : roots (14) 15 = 2283733.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer4_twiddle_value_15 /=. qed.
lemma layer4_root_spec_15 : roots (14) 15 = root_spec 31.
proof. rewrite layer4_root_15 /root_spec /reverse8; by simplify. qed.

lemma layer4_twiddles : twiddles_valid (14) 16.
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
case (b = 7) => E7.
+ by rewrite E7 /= layer4_twiddle_value_7 /=.
case (b = 8) => E8.
+ by rewrite E8 /= layer4_twiddle_value_8 /=.
case (b = 9) => E9.
+ by rewrite E9 /= layer4_twiddle_value_9 /=.
case (b = 10) => E10.
+ by rewrite E10 /= layer4_twiddle_value_10 /=.
case (b = 11) => E11.
+ by rewrite E11 /= layer4_twiddle_value_11 /=.
case (b = 12) => E12.
+ by rewrite E12 /= layer4_twiddle_value_12 /=.
case (b = 13) => E13.
+ by rewrite E13 /= layer4_twiddle_value_13 /=.
case (b = 14) => E14.
+ by rewrite E14 /= layer4_twiddle_value_14 /=.
have -> : b = 15 by smt().
by rewrite /= layer4_twiddle_value_15 /=.
qed.

lemma layer4_layer_functional (ap : BArray1024.t) :
  Layer4.input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (14) /\ lAYER=3 ==>
    Layer4.Shared.stage ap res.`1 8 16 (MLDSALayer.roots (14)) /\
    Layer4.output_bound res.`1 /\ res.`2=W64.of_int 30].
proof.
move=> Hi.
have H := Layer4.layer_functional ap 3 8 16 (14)
  layer4_admissible _ _ _ _ _ _ layer4_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer4_layer_total (ap : BArray1024.t) :
  Layer4.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (14) /\ lAYER=3 ==>
    Layer4.Shared.stage ap res.`1 8 16 (MLDSALayer.roots (14)) /\
    Layer4.output_bound res.`1 /\ res.`2=W64.of_int 30] = 1%r.
proof.
move=> Hi.
have H := Layer4.layer_total ap 3 8 16 (14)
  layer4_admissible _ _ _ _ _ _ layer4_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer4_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (14) /\ lAYER=3 /\ Layer4.input_bound ap ==>
    Layer4.Shared.stage ap res.`1 8 16 (MLDSALayer.roots (14)) /\
    Layer4.output_bound res.`1 /\ res.`2=W64.of_int 30].
proof.
case (Layer4.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer4_layer_functional ap Hi) => /#.
qed.
