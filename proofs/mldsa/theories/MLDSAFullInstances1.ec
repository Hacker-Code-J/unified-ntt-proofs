(* Generated scalar instance 1; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer1 with
  op input_limit <- 16769025,
  op output_limit <- 25149442.
lemma layer1_admissible : Layer1.admissible.
proof. by rewrite /Layer1.admissible /=. qed.

lemma layer1_twiddle_value_0 : W32.to_sint (twiddle 1) = -2608894.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_root_0 : roots (0) 0 = 3765607.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer1_twiddle_value_0 /=. qed.
lemma layer1_root_spec_0 : roots (0) 0 = root_spec 2.
proof. rewrite layer1_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer1_twiddle_value_1 : W32.to_sint (twiddle 2) = -518909.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_root_1 : roots (0) 1 = 3761513.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer1_twiddle_value_1 /=. qed.
lemma layer1_root_spec_1 : roots (0) 1 = root_spec 3.
proof. rewrite layer1_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer1_twiddles : twiddles_valid (0) 2.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer1_twiddle_value_0 /=.
have -> : b = 1 by smt().
by rewrite /= layer1_twiddle_value_1 /=.
qed.

lemma layer1_layer_functional (ap : BArray1024.t) :
  Layer1.input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (0) /\ lAYER=6 ==>
    Layer1.Shared.stage ap res.`1 64 2 (MLDSALayer.roots (0)) /\
    Layer1.output_bound res.`1 /\ res.`2=W64.of_int 2].
proof.
move=> Hi.
have H := Layer1.layer_functional ap 6 64 2 (0)
  layer1_admissible _ _ _ _ _ _ layer1_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer1_layer_total (ap : BArray1024.t) :
  Layer1.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (0) /\ lAYER=6 ==>
    Layer1.Shared.stage ap res.`1 64 2 (MLDSALayer.roots (0)) /\
    Layer1.output_bound res.`1 /\ res.`2=W64.of_int 2] = 1%r.
proof.
move=> Hi.
have H := Layer1.layer_total ap 6 64 2 (0)
  layer1_admissible _ _ _ _ _ _ layer1_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer1_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (0) /\ lAYER=6 /\ Layer1.input_bound ap ==>
    Layer1.Shared.stage ap res.`1 64 2 (MLDSALayer.roots (0)) /\
    Layer1.output_bound res.`1 /\ res.`2=W64.of_int 2].
proof.
case (Layer1.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer1_layer_functional ap Hi) => /#.
qed.
