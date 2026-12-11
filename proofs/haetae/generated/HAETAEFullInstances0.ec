(* Generated instance 0 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget HAETAELayer HAETAELayerView HAETAEFullView.

clone LayerBounds as Layer0 with
  op input_limit <- 65536,
  op output_limit <- 131072.
lemma layer0_admissible : Layer0.admissible.
proof. by rewrite /Layer0.admissible /=. qed.

lemma layer0_twiddle_value_0 : W32.to_sint (twiddle 1) = 26964.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_root_0 : roots 0 0 = 28837.
proof. by rewrite /roots /decode /= layer0_twiddle_value_0 /=. qed.
lemma layer0_root_spec_0 : roots 0 0 = root_spec 1.
proof. rewrite layer0_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer0_twiddles : twiddles_valid 0 1.
proof.
move=> b Hb.
have -> : b = 0 by smt().
by rewrite /= layer0_twiddle_value_0 /=.
qed.

lemma layer0_layer_functional (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=128 /\ zetasctr=0 ==>
    Layer0.Shared.stage ap res.`1 128 1 (HAETAELayer.roots 0) /\
    Layer0.output_bound res.`1 /\ res.`2=1 /\ res.`3=64].
proof.
move=> Hi.
have H := Layer0.layer_functional ap 128 1 0
  layer0_admissible _ _ _ _ layer0_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer0_layer_call (ap : BArray1024.t) :
  hoare [HAETAELayerView.layer :
    rp=ap /\ len=128 /\ zetasctr=0 /\ Layer0.input_bound ap ==>
    Layer0.Shared.stage ap res.`1 128 1 (HAETAELayer.roots 0) /\
    Layer0.output_bound res.`1 /\ res.`2=1 /\ res.`3=64].
proof.
case (Layer0.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer0_layer_functional ap Hi) => /#.
qed.
lemma layer0_layer_total (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=128 /\ zetasctr=0 ==>
    Layer0.Shared.stage ap res.`1 128 1 (HAETAELayer.roots 0) /\
    Layer0.output_bound res.`1 /\ res.`2=1 /\ res.`3=64] = 1%r.
proof.
move=> Hi.
have H := Layer0.layer_total ap 128 1 0
  layer0_admissible _ _ _ _ layer0_twiddles Hi; first 4 done.
exact H.
qed.
