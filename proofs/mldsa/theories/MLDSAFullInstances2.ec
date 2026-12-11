(* Generated scalar instance 2; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer2 with
  op input_limit <- 25149442,
  op output_limit <- 33529859.
lemma layer2_admissible : Layer2.admissible.
proof. by rewrite /Layer2.admissible /=. qed.

lemma layer2_twiddle_value_0 : W32.to_sint (twiddle 3) = 237124.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_0 : roots (2) 0 = 5178923.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer2_twiddle_value_0 /=. qed.
lemma layer2_root_spec_0 : roots (2) 0 = root_spec 4.
proof. rewrite layer2_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddle_value_1 : W32.to_sint (twiddle 4) = -777960.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_1 : roots (2) 1 = 5496691.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer2_twiddle_value_1 /=. qed.
lemma layer2_root_spec_1 : roots (2) 1 = root_spec 5.
proof. rewrite layer2_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddle_value_2 : W32.to_sint (twiddle 5) = -876248.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_2 : roots (2) 2 = 5234739.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer2_twiddle_value_2 /=. qed.
lemma layer2_root_spec_2 : roots (2) 2 = root_spec 6.
proof. rewrite layer2_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddle_value_3 : W32.to_sint (twiddle 6) = 466468.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_3 : roots (2) 3 = 5178987.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer2_twiddle_value_3 /=. qed.
lemma layer2_root_spec_3 : roots (2) 3 = root_spec 7.
proof. rewrite layer2_root_3 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddles : twiddles_valid (2) 4.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer2_twiddle_value_0 /=.
case (b = 1) => E1.
+ by rewrite E1 /= layer2_twiddle_value_1 /=.
case (b = 2) => E2.
+ by rewrite E2 /= layer2_twiddle_value_2 /=.
have -> : b = 3 by smt().
by rewrite /= layer2_twiddle_value_3 /=.
qed.

lemma layer2_layer_functional (ap : BArray1024.t) :
  Layer2.input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (2) /\ lAYER=5 ==>
    Layer2.Shared.stage ap res.`1 32 4 (MLDSALayer.roots (2)) /\
    Layer2.output_bound res.`1 /\ res.`2=W64.of_int 6].
proof.
move=> Hi.
have H := Layer2.layer_functional ap 5 32 4 (2)
  layer2_admissible _ _ _ _ _ _ layer2_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer2_layer_total (ap : BArray1024.t) :
  Layer2.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (2) /\ lAYER=5 ==>
    Layer2.Shared.stage ap res.`1 32 4 (MLDSALayer.roots (2)) /\
    Layer2.output_bound res.`1 /\ res.`2=W64.of_int 6] = 1%r.
proof.
move=> Hi.
have H := Layer2.layer_total ap 5 32 4 (2)
  layer2_admissible _ _ _ _ _ _ layer2_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer2_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (2) /\ lAYER=5 /\ Layer2.input_bound ap ==>
    Layer2.Shared.stage ap res.`1 32 4 (MLDSALayer.roots (2)) /\
    Layer2.output_bound res.`1 /\ res.`2=W64.of_int 6].
proof.
case (Layer2.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer2_layer_functional ap Hi) => /#.
qed.
