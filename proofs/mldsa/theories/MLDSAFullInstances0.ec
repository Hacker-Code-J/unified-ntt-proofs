(* Generated scalar instance 0; explicit counter origin. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSALayer MLDSAFullView.

clone MLDSALayer.LayerBounds as Layer0 with
  op input_limit <- 8388608,
  op output_limit <- 16769025.
lemma layer0_admissible : Layer0.admissible.
proof. by rewrite /Layer0.admissible /=. qed.

lemma layer0_twiddle_value_0 : W32.to_sint (twiddle 0) = 25847.
proof.
rewrite /twiddle /MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer0_root_0 : roots (-1) 0 = 4808194.
proof. by rewrite /roots /decode /MLDSAArithmetic.decode /=
  layer0_twiddle_value_0 /=. qed.
lemma layer0_root_spec_0 : roots (-1) 0 = root_spec 1.
proof. rewrite layer0_root_0 /root_spec /reverse8; by simplify. qed.

lemma layer0_twiddles : twiddles_valid (-1) 1.
proof.
move=> b Hb.
have -> : b = 0 by smt().
by rewrite /= layer0_twiddle_value_0 /=.
qed.

lemma layer0_layer_functional (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (-1) /\ lAYER=7 ==>
    Layer0.Shared.stage ap res.`1 128 1 (MLDSALayer.roots (-1)) /\
    Layer0.output_bound res.`1 /\ res.`2=W64.of_int 0].
proof.
move=> Hi.
have H := Layer0.layer_functional ap 7 128 1 (-1)
  layer0_admissible _ _ _ _ _ _ layer0_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer0_layer_total (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer : polynomial=ap /\ zeta_i=W64.of_int (-1) /\ lAYER=7 ==>
    Layer0.Shared.stage ap res.`1 128 1 (MLDSALayer.roots (-1)) /\
    Layer0.output_bound res.`1 /\ res.`2=W64.of_int 0] = 1%r.
proof.
move=> Hi.
have H := Layer0.layer_total ap 7 128 1 (-1)
  layer0_admissible _ _ _ _ _ _ layer0_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer0_layer_call (ap : BArray1024.t) :
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int (-1) /\ lAYER=7 /\ Layer0.input_bound ap ==>
    Layer0.Shared.stage ap res.`1 128 1 (MLDSALayer.roots (-1)) /\
    Layer0.output_bound res.`1 /\ res.`2=W64.of_int 0].
proof.
case (Layer0.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer0_layer_functional ap Hi) => /#.
qed.
