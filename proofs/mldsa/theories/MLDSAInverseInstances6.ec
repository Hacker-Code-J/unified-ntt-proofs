(* Generated concrete inverse stage 6; native source table and descending counter. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseLayer.

clone MLDSAInverseLayer.InverseBounds as Layer6 with
  op input_limit <- 536346688.

lemma layer6_admissible : Layer6.admissible.
proof. by rewrite /Layer6.admissible /Layer6.output_limit /=. qed.

lemma layer6_twiddle_value_0 : W32.to_sint (twiddle 2) = -518909.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.
lemma layer6_twiddle_value_1 : W32.to_sint (twiddle 1) = -2608894.
proof.
rewrite /twiddle /MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R
  BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma layer6_twiddles : twiddles_valid 3 2.
proof.
move=> b Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer6_twiddle_value_0 /=.
have -> : b = 1 by smt().
by rewrite /= layer6_twiddle_value_1 /=.
qed.

lemma layer6_functional (ap:BArray1024.t) :
  Layer6.input_bound ap =>
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 3 /\ lAYER=6 ==>
    Layer6.Shared.stage ap res.`1 64 2 (MLDSAInverseLayer.roots 3) /\
    Layer6.output_bound res.`1 /\ res.`2=W64.of_int 1].
proof.
move=> Hi.
have H := Layer6.layer_functional ap 6 64 2 3
  layer6_admissible _ _ _ _ _ _ layer6_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer6_total (ap:BArray1024.t) :
  Layer6.input_bound ap =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 3 /\ lAYER=6 ==>
    Layer6.Shared.stage ap res.`1 64 2 (MLDSAInverseLayer.roots 3) /\
    Layer6.output_bound res.`1 /\ res.`2=W64.of_int 1] = 1%r.
proof.
move=> Hi.
have H := Layer6.layer_total ap 6 64 2 3
  layer6_admissible _ _ _ _ _ _ layer6_twiddles Hi; first 6 done.
exact H.
qed.

lemma layer6_call (ap:BArray1024.t) :
  hoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int 3 /\ lAYER=6 /\ Layer6.input_bound ap ==>
    Layer6.Shared.stage ap res.`1 64 2 (MLDSAInverseLayer.roots 3) /\
    Layer6.output_bound res.`1 /\ res.`2=W64.of_int 1].
proof.
case (Layer6.input_bound ap) => Hi; last by exfalso => /#.
by conseq (layer6_functional ap Hi) => /#.
qed.
