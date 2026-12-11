(* Generated instance 2 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray512 BArray256 MLKEMRefTarget MLKEMLayer.
require import MLKEMLayerView MLKEMFullView.

clone LayerBounds as Layer2 with
  op input_limit <- 10754,
  op output_limit <- 14083.
lemma layer2_admissible : Layer2.admissible.
proof. by rewrite /Layer2.admissible /=. qed.

lemma layer2_twiddle_value_0 : W16.to_sint (twiddle 4) = 1493.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer2_root_0 : roots 3 0 = 2642.
proof. by rewrite /roots /decode /= layer2_twiddle_value_0 /=. qed.
lemma layer2_root_spec_0 : roots 3 0 = root_spec 4.
proof. rewrite layer2_root_0 /root_spec /reverse7; by simplify. qed.

lemma layer2_twiddle_value_1 : W16.to_sint (twiddle 5) = 1422.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer2_root_1 : roots 3 1 = 630.
proof. by rewrite /roots /decode /= layer2_twiddle_value_1 /=. qed.
lemma layer2_root_spec_1 : roots 3 1 = root_spec 5.
proof. rewrite layer2_root_1 /root_spec /reverse7; by simplify. qed.

lemma layer2_twiddle_value_2 : W16.to_sint (twiddle 6) = 287.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer2_root_2 : roots 3 2 = 1897.
proof. by rewrite /roots /decode /= layer2_twiddle_value_2 /=. qed.
lemma layer2_root_spec_2 : roots 3 2 = root_spec 6.
proof. rewrite layer2_root_2 /root_spec /reverse7; by simplify. qed.

lemma layer2_twiddle_value_3 : W16.to_sint (twiddle 7) = 202.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer2_root_3 : roots 3 3 = 848.
proof. by rewrite /roots /decode /= layer2_twiddle_value_3 /=. qed.
lemma layer2_root_spec_3 : roots 3 3 = root_spec 7.
proof. rewrite layer2_root_3 /root_spec /reverse7; by simplify. qed.

lemma layer2_twiddles : twiddles_valid 3 4.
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

lemma layer2_layer_functional (ap : BArray512.t) :
  Layer2.input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=32 /\ zetasctr=3 ==>
    Layer2.Shared.stage ap res.`1 32 4 (MLKEMLayer.roots 3) /\
    Layer2.output_bound res.`1 /\ res.`2=7 /\ res.`3=16].
proof.
move=> Hi.
have H := Layer2.layer_functional ap 32 4 3
  layer2_admissible _ _ _ _ layer2_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer2_layer_call (ap : BArray512.t) :
  hoare [MLKEMLayerView.layer :
    rp=ap /\ len=32 /\ zetasctr=3 /\ Layer2.input_bound ap ==>
    Layer2.Shared.stage ap res.`1 32 4 (MLKEMLayer.roots 3) /\
    Layer2.output_bound res.`1 /\ res.`2=7 /\ res.`3=16].
proof.
case (Layer2.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer2_layer_functional ap Hi) => /#.
qed.
lemma layer2_layer_total (ap : BArray512.t) :
  Layer2.input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=32 /\ zetasctr=3 ==>
    Layer2.Shared.stage ap res.`1 32 4 (MLKEMLayer.roots 3) /\
    Layer2.output_bound res.`1 /\ res.`2=7 /\ res.`3=16] = 1%r.
proof.
move=> Hi.
have H := Layer2.layer_total ap 32 4 3
  layer2_admissible _ _ _ _ layer2_twiddles Hi; first 4 done.
exact H.
qed.
