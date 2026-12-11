(* Generated instance 3 of the frozen shared layer rule. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray512 BArray256 MLKEMRefTarget MLKEMLayer.
require import MLKEMLayerView MLKEMFullView.

clone LayerBounds as Layer3 with
  op input_limit <- 14083,
  op output_limit <- 17412.
lemma layer3_admissible : Layer3.admissible.
proof. by rewrite /Layer3.admissible /=. qed.

lemma layer3_twiddle_value_0 : W16.to_sint (twiddle 8) = 3158.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_0 : roots 7 0 = 1062.
proof. by rewrite /roots /decode /= layer3_twiddle_value_0 /=. qed.
lemma layer3_root_spec_0 : roots 7 0 = root_spec 8.
proof. rewrite layer3_root_0 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_1 : W16.to_sint (twiddle 9) = 622.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_1 : roots 7 1 = 1919.
proof. by rewrite /roots /decode /= layer3_twiddle_value_1 /=. qed.
lemma layer3_root_spec_1 : roots 7 1 = root_spec 9.
proof. rewrite layer3_root_1 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_2 : W16.to_sint (twiddle 10) = 1577.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_2 : roots 7 2 = 193.
proof. by rewrite /roots /decode /= layer3_twiddle_value_2 /=. qed.
lemma layer3_root_spec_2 : roots 7 2 = root_spec 10.
proof. rewrite layer3_root_2 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_3 : W16.to_sint (twiddle 11) = 182.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_3 : roots 7 3 = 797.
proof. by rewrite /roots /decode /= layer3_twiddle_value_3 /=. qed.
lemma layer3_root_spec_3 : roots 7 3 = root_spec 11.
proof. rewrite layer3_root_3 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_4 : W16.to_sint (twiddle 12) = 962.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_4 : roots 7 4 = 2786.
proof. by rewrite /roots /decode /= layer3_twiddle_value_4 /=. qed.
lemma layer3_root_spec_4 : roots 7 4 = root_spec 12.
proof. rewrite layer3_root_4 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_5 : W16.to_sint (twiddle 13) = 2127.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_5 : roots 7 5 = 3260.
proof. by rewrite /roots /decode /= layer3_twiddle_value_5 /=. qed.
lemma layer3_root_spec_5 : roots 7 5 = root_spec 13.
proof. rewrite layer3_root_5 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_6 : W16.to_sint (twiddle 14) = 1855.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_6 : roots 7 6 = 569.
proof. by rewrite /roots /decode /= layer3_twiddle_value_6 /=. qed.
lemma layer3_root_spec_6 : roots 7 6 = root_spec 14.
proof. rewrite layer3_root_6 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddle_value_7 : W16.to_sint (twiddle 15) = 1468.
proof.
rewrite /twiddle /MLKEMRefTarget.jzetas BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.
lemma layer3_root_7 : roots 7 7 = 1746.
proof. by rewrite /roots /decode /= layer3_twiddle_value_7 /=. qed.
lemma layer3_root_spec_7 : roots 7 7 = root_spec 15.
proof. rewrite layer3_root_7 /root_spec /reverse7; by simplify. qed.

lemma layer3_twiddles : twiddles_valid 7 8.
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

lemma layer3_layer_functional (ap : BArray512.t) :
  Layer3.input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=16 /\ zetasctr=7 ==>
    Layer3.Shared.stage ap res.`1 16 8 (MLKEMLayer.roots 7) /\
    Layer3.output_bound res.`1 /\ res.`2=15 /\ res.`3=8].
proof.
move=> Hi.
have H := Layer3.layer_functional ap 16 8 7
  layer3_admissible _ _ _ _ layer3_twiddles Hi; first 4 done.
exact H.
qed.
lemma layer3_layer_call (ap : BArray512.t) :
  hoare [MLKEMLayerView.layer :
    rp=ap /\ len=16 /\ zetasctr=7 /\ Layer3.input_bound ap ==>
    Layer3.Shared.stage ap res.`1 16 8 (MLKEMLayer.roots 7) /\
    Layer3.output_bound res.`1 /\ res.`2=15 /\ res.`3=8].
proof.
case (Layer3.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer3_layer_functional ap Hi) => /#.
qed.
lemma layer3_layer_total (ap : BArray512.t) :
  Layer3.input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=16 /\ zetasctr=7 ==>
    Layer3.Shared.stage ap res.`1 16 8 (MLKEMLayer.roots 7) /\
    Layer3.output_bound res.`1 /\ res.`2=15 /\ res.`3=8] = 1%r.
proof.
move=> Hi.
have H := Layer3.layer_total ap 16 8 7
  layer3_admissible _ _ _ _ layer3_twiddles Hi; first 4 done.
exact H.
qed.
