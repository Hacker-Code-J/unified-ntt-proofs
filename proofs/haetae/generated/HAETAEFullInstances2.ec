(* Generated instance 2 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget HAETAELayer HAETAELayerView HAETAEFullView.

clone LayerBounds as Layer2 with
  op input_limit <- 262144,
  op output_limit <- 524288.
lemma layer2_admissible : Layer2.admissible.
proof. by rewrite /Layer2.admissible /=. qed.

lemma layer2_twiddle_value_0 : W32.to_sint (twiddle 4) = 30746.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_0 : roots 3 0 = 17287.
proof. by rewrite /roots /decode /= layer2_twiddle_value_0 /=. qed.
lemma layer2_root_spec_0 : roots 3 0 = root_spec 4.
proof. rewrite layer2_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddle_value_1 : W32.to_sint (twiddle 5) = 20243.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_1 : roots 3 1 = 13268.
proof. by rewrite /roots /decode /= layer2_twiddle_value_1 /=. qed.
lemma layer2_root_spec_1 : roots 3 1 = root_spec 5.
proof. rewrite layer2_root_1 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddle_value_2 : W32.to_sint (twiddle 6) = 19064.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_2 : roots 3 2 = 24647.
proof. by rewrite /roots /decode /= layer2_twiddle_value_2 /=. qed.
lemma layer2_root_spec_2 : roots 3 2 = root_spec 6.
proof. rewrite layer2_root_2 /root_spec /reverse8; by simplify. qed.

lemma layer2_twiddle_value_3 : W32.to_sint (twiddle 7) = -31218.
proof.
rewrite /twiddle /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer2_root_3 : roots 3 3 = 5818.
proof. by rewrite /roots /decode /= layer2_twiddle_value_3 /=. qed.
lemma layer2_root_spec_3 : roots 3 3 = root_spec 7.
proof. rewrite layer2_root_3 /root_spec /reverse8; by simplify. qed.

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

lemma layer2_layer_functional (ap : BArray1024.t) :
  Layer2.input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=32 /\ zetasctr=3 ==>
    Layer2.Shared.stage ap res.`1 32 4 (HAETAELayer.roots 3) /\
    Layer2.output_bound res.`1 /\ res.`2=7 /\ res.`3=16].
proof.
move=> Hi.
have H := Layer2.layer_functional ap 32 4 3
  layer2_admissible _ _ _ _ layer2_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer2_layer_call (ap : BArray1024.t) :
  hoare [HAETAELayerView.layer :
    rp=ap /\ len=32 /\ zetasctr=3 /\ Layer2.input_bound ap ==>
    Layer2.Shared.stage ap res.`1 32 4 (HAETAELayer.roots 3) /\
    Layer2.output_bound res.`1 /\ res.`2=7 /\ res.`3=16].
proof.
case (Layer2.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer2_layer_functional ap Hi) => /#.
qed.
lemma layer2_layer_total (ap : BArray1024.t) :
  Layer2.input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=32 /\ zetasctr=3 ==>
    Layer2.Shared.stage ap res.`1 32 4 (HAETAELayer.roots 3) /\
    Layer2.output_bound res.`1 /\ res.`2=7 /\ res.`3=16] = 1%r.
proof.
move=> Hi.
have H := Layer2.layer_total ap 32 4 3
  layer2_admissible _ _ _ _ layer2_twiddles Hi; first 4 done.
exact H.
qed.
