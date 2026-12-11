(* Generated concrete inverse stage 7; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer7 with
  op input_limit <- 1072693376.

lemma layer7_admissible : Layer7.admissible.
proof. by rewrite /Layer7.admissible /Layer7.output_limit /=. qed.

lemma layer7_twiddle_value_0 : W32.to_sint (twiddle 0) = 25847.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer7_twiddles : twiddles_valid 1 1.
proof.
move=> b Hb.
have -> : b = 0 by smt().
by rewrite /= layer7_twiddle_value_0 /=.
qed.

lemma layer7_functional (ap:BArray1024.t) :
  Layer7.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 1 /\ lAYER=7 ==>
    Layer7.Shared.stage ap res.`1 128 1 (MLDSAInverseLayer.roots 1) /\
    Layer7.output_bound res.`1 /\ res.`2=W64.of_int 0].
proof.
move=> Hi.
have H := Layer7.layer_functional ap 7 128 1 1
  layer7_admissible _ _ _ _ _ _ layer7_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer7_total (ap:BArray1024.t) :
  Layer7.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 1 /\ lAYER=7 ==>
    Layer7.Shared.stage ap res.`1 128 1 (MLDSAInverseLayer.roots 1) /\
    Layer7.output_bound res.`1 /\ res.`2=W64.of_int 0] = 1%r.
proof.
move=> Hi.
have H := Layer7.layer_total ap 7 128 1 1
  layer7_admissible _ _ _ _ _ _ layer7_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer7_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 1 /\ lAYER=7 /\ Layer7.input_bound ap ==>
    Layer7.Shared.stage ap res.`1 128 1 (MLDSAInverseLayer.roots 1) /\
    Layer7.output_bound res.`1 /\ res.`2=W64.of_int 0].
proof.
case (Layer7.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer7_functional ap Hi) => /#.
qed.
