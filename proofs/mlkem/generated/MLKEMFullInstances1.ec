(* Generated instance 1 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray512 BArray256 MLKEMRefTarget MLKEMLayer.
require import MLKEMLayerView MLKEMFullView.

clone LayerBounds as Layer1 with
  op input_limit <- 7425,
  op output_limit <- 10754.
lemma layer1_admissible : Layer1.admissible.
proof. by rewrite /Layer1.admissible /=. qed.

lemma layer1_twiddle_value_0 : W16.to_sint (twiddle 2) = 2970.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer1_root_0 : roots 1 0 = 2580.
proof. by rewrite /roots /decode /= layer1_twiddle_value_0 /=. qed.
lemma layer1_root_spec_0 : roots 1 0 = root_spec 2.
proof. rewrite layer1_root_0 /root_spec /reverse7; by simplify. qed.

lemma layer1_twiddle_value_1 : W16.to_sint (twiddle 3) = 1812.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer1_root_1 : roots 1 1 = 3289.
proof. by rewrite /roots /decode /= layer1_twiddle_value_1 /=. qed.
lemma layer1_root_spec_1 : roots 1 1 = root_spec 3.
proof. rewrite layer1_root_1 /root_spec /reverse7; by simplify. qed.

lemma layer1_twiddles : twiddles_valid 1 2.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer1_twiddle_value_0 /=.
have -> : b = 1 by smt().
by rewrite /= layer1_twiddle_value_1 /=.
qed.

lemma layer1_layer_functional (ap : BArray512.t) :
  Layer1.input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=64 /\ zetasctr=1 ==>
    Layer1.Shared.stage ap res.`1 64 2 (MLKEMLayer.roots 1) /\
    Layer1.output_bound res.`1 /\ res.`2=3 /\ res.`3=32].
proof.
move=> Hi.
have H := Layer1.layer_functional ap 64 2 1
  layer1_admissible _ _ _ _ layer1_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer1_layer_call (ap : BArray512.t) :
  hoare [MLKEMLayerView.layer :
    rp=ap /\ len=64 /\ zetasctr=1 /\ Layer1.input_bound ap ==>
    Layer1.Shared.stage ap res.`1 64 2 (MLKEMLayer.roots 1) /\
    Layer1.output_bound res.`1 /\ res.`2=3 /\ res.`3=32].
proof.
case (Layer1.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer1_layer_functional ap Hi) => /#.
qed.
lemma layer1_layer_total (ap : BArray512.t) :
  Layer1.input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=64 /\ zetasctr=1 ==>
    Layer1.Shared.stage ap res.`1 64 2 (MLKEMLayer.roots 1) /\
    Layer1.output_bound res.`1 /\ res.`2=3 /\ res.`3=32] = 1%r.
proof.
move=> Hi.
have H := Layer1.layer_total ap 64 2 1
  layer1_admissible _ _ _ _ layer1_twiddles Hi; first 4 done.
exact H.
qed.
