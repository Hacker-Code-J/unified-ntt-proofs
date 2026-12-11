(* Generated scalar instance 3; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer3 with
  op input_limit <- 33529859,
  op output_limit <- 41910276.
lemma layer3_admissible : Layer3.admissible.
proof. by rewrite /Layer3.admissible /=. qed.

lemma layer3_twiddle_value_0 : W32.to_sint (twiddle 7) = 1826347.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_0 : roots (6) 0 = 7778734.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_0 /=. qed.
lemma layer3_root_spec_0 : roots (6) 0 = root_spec 8.
proof. rewrite layer3_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_1 : W32.to_sint (twiddle 8) = 2353451.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_1 : roots (6) 1 = 3542485.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_1 /=. qed.
lemma layer3_root_spec_1 : roots (6) 1 = root_spec 9.
proof. rewrite layer3_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_2 : W32.to_sint (twiddle 9) = -359251.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_2 : roots (6) 2 = 2682288.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_2 /=. qed.
lemma layer3_root_spec_2 : roots (6) 2 = root_spec 10.
proof. rewrite layer3_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_3 : W32.to_sint (twiddle 10) = -2091905.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_3 : roots (6) 3 = 2129892.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_3 /=. qed.
lemma layer3_root_spec_3 : roots (6) 3 = root_spec 11.
proof. rewrite layer3_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_4 : W32.to_sint (twiddle 11) = 3119733.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_4 : roots (6) 4 = 3764867.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_4 /=. qed.
lemma layer3_root_spec_4 : roots (6) 4 = root_spec 12.
proof. rewrite layer3_root_4 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_5 : W32.to_sint (twiddle 12) = -2884855.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_5 : roots (6) 5 = 7375178.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_5 /=. qed.
lemma layer3_root_spec_5 : roots (6) 5 = root_spec 13.
proof. rewrite layer3_root_5 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_6 : W32.to_sint (twiddle 13) = 3111497.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_6 : roots (6) 6 = 557458.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_6 /=. qed.
lemma layer3_root_spec_6 : roots (6) 6 = root_spec 14.
proof. rewrite layer3_root_6 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddle_value_7 : W32.to_sint (twiddle 14) = 2680103.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer3_root_7 : roots (6) 7 = 7159240.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer3_twiddle_value_7 /=. qed.
lemma layer3_root_spec_7 : roots (6) 7 = root_spec 15.
proof. rewrite layer3_root_7 /root_spec /reverse8; by simplify. qed.

lemma layer3_twiddles : twiddles_valid (6) 8.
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
have -> : b = 7 by smt().
by rewrite /= layer3_twiddle_value_7 /=.
qed.

lemma layer3_layer_functional (ap : BArray1024.t) :
  Layer3.input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (6) /\ lAYER=4 ==>
    Layer3.Shared.stage ap res.`1 16 8 (MLDSALayer.roots (6)) /\
    Layer3.output_bound res.`1 /\ res.`2=W64.of_int 14].
proof.
move=> Hi.
have H := Layer3.layer_functional ap 4 16 8 (6)
  layer3_admissible _ _ _ _ _ _ layer3_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer3_layer_total (ap : BArray1024.t) :
  Layer3.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (6) /\ lAYER=4 ==>
    Layer3.Shared.stage ap res.`1 16 8 (MLDSALayer.roots (6)) /\
    Layer3.output_bound res.`1 /\ res.`2=W64.of_int 14] = 1%r.
proof.
move=> Hi.
have H := Layer3.layer_total ap 4 16 8 (6)
  layer3_admissible _ _ _ _ _ _ layer3_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer3_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (6) /\ lAYER=4 /\ Layer3.input_bound ap ==>
    Layer3.Shared.stage ap res.`1 16 8 (MLDSALayer.roots (6)) /\
    Layer3.output_bound res.`1 /\ res.`2=W64.of_int 14].
proof.
case (Layer3.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer3_layer_functional ap Hi) => /#.
qed.
