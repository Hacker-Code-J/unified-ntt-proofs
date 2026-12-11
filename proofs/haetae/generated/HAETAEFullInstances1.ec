(* Generated instance 1 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget HAETAELayer HAETAELayerView HAETAEFullView.

clone LayerBounds as Layer1 with
  op input_limit <- 131072,
  op output_limit <- 262144.
lemma layer1_admissible : Layer1.admissible.
proof. by rewrite /Layer1.admissible /=. qed.

lemma layer1_twiddle_value_0 : W32.to_sint (twiddle 2) = -16505.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_root_0 : roots 1 0 = 16153.
proof. by rewrite /roots /decode /= layer1_twiddle_value_0 /=. qed.
lemma layer1_root_spec_0 : roots 1 0 = root_spec 2.
proof. rewrite layer1_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer1_twiddle_value_1 : W32.to_sint (twiddle 3) = 22229.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer1_root_1 : roots 1 1 = 20201.
proof. by rewrite /roots /decode /= layer1_twiddle_value_1 /=. qed.
lemma layer1_root_spec_1 : roots 1 1 = root_spec 3.
proof. rewrite layer1_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer1_twiddles : twiddles_valid 1 2.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer1_twiddle_value_0 /=.
have -> : b = 1 by smt().
by rewrite /= layer1_twiddle_value_1 /=.
qed.

lemma layer1_layer_functional (ap : BArray1024.t) :
  Layer1.input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=64 /\ zetasctr=1 ==>
    Layer1.Shared.stage ap res.`1 64 2 (HAETAELayer.roots 1) /\
    Layer1.output_bound res.`1 /\ res.`2=3 /\ res.`3=32].
proof.
move=> Hi.
have H := Layer1.layer_functional ap 64 2 1
  layer1_admissible _ _ _ _ layer1_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer1_layer_call (ap : BArray1024.t) :
  hoare [HAETAELayerView.layer :
    rp=ap /\ len=64 /\ zetasctr=1 /\ Layer1.input_bound ap ==>
    Layer1.Shared.stage ap res.`1 64 2 (HAETAELayer.roots 1) /\
    Layer1.output_bound res.`1 /\ res.`2=3 /\ res.`3=32].
proof.
case (Layer1.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer1_layer_functional ap Hi) => /#.
qed.
lemma layer1_layer_total (ap : BArray1024.t) :
  Layer1.input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=64 /\ zetasctr=1 ==>
    Layer1.Shared.stage ap res.`1 64 2 (HAETAELayer.roots 1) /\
    Layer1.output_bound res.`1 /\ res.`2=3 /\ res.`3=32] = 1%r.
proof.
move=> Hi.
have H := Layer1.layer_total ap 64 2 1
  layer1_admissible _ _ _ _ layer1_twiddles Hi; first 4 done.
exact H.
qed.
