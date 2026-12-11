(* Generated instance 0 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray512 BArray256 MLKEMRefTarget MLKEMLayer.
require import MLKEMLayerView MLKEMFullView.

clone LayerBounds as Layer0 with
  op input_limit <- 4096,
  op output_limit <- 7425.
lemma layer0_admissible : Layer0.admissible.
proof. by rewrite /Layer0.admissible /=. qed.

lemma layer0_twiddle_value_0 : W16.to_sint (twiddle 1) = 2571.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer0_root_0 : roots 0 0 = 1729.
proof. by rewrite /roots /decode /= layer0_twiddle_value_0 /=. qed.
lemma layer0_root_spec_0 : roots 0 0 = root_spec 1.
proof. rewrite layer0_root_0 /root_spec /reverse7; by simplify. qed.

lemma layer0_twiddles : twiddles_valid 0 1.
proof.
move=> b Hb.
have -> : b = 0 by smt().
by rewrite /= layer0_twiddle_value_0 /=.
qed.

lemma layer0_layer_functional (ap : BArray512.t) :
  Layer0.input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=128 /\ zetasctr=0 ==>
    Layer0.Shared.stage ap res.`1 128 1 (MLKEMLayer.roots 0) /\
    Layer0.output_bound res.`1 /\ res.`2=1 /\ res.`3=64].
proof.
move=> Hi.
have H := Layer0.layer_functional ap 128 1 0
  layer0_admissible _ _ _ _ layer0_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer0_layer_call (ap : BArray512.t) :
  hoare [MLKEMLayerView.layer :
    rp=ap /\ len=128 /\ zetasctr=0 /\ Layer0.input_bound ap ==>
    Layer0.Shared.stage ap res.`1 128 1 (MLKEMLayer.roots 0) /\
    Layer0.output_bound res.`1 /\ res.`2=1 /\ res.`3=64].
proof.
case (Layer0.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer0_layer_functional ap Hi) => /#.
qed.
lemma layer0_layer_total (ap : BArray512.t) :
  Layer0.input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=128 /\ zetasctr=0 ==>
    Layer0.Shared.stage ap res.`1 128 1 (MLKEMLayer.roots 0) /\
    Layer0.output_bound res.`1 /\ res.`2=1 /\ res.`3=64] = 1%r.
proof.
move=> Hi.
have H := Layer0.layer_total ap 128 1 0
  layer0_admissible _ _ _ _ layer0_twiddles Hi; first 4 done.
exact H.
qed.
