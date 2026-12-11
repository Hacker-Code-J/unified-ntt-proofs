(* M20 R2 adapter: composition of the seven ML-KEM inverse layers and the final
   scaling loop into an explicit trace relation, transported to the original
   _poly_invntt by MLKEMInverseSource. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray256 BArray512 R2Target MLKEMInverseArithmetic.
require import MLKEMInverseView MLKEMInverseLayer MLKEMInverseInstances.
require MLKEMInverseSource.
import Ring.IntID IntOrder.

module MLKEMInverseTrace = {
  proc full_trace(rp:BArray512.t) : BArray512.t list * BArray512.t = {
    var a0,a1,a2,a3,a4,a5,a6,a7,out:BArray512.t;
    var c:int;
    a0 <- rp;
    (a1, c) <@ MLKEMInverseView.layer(a0, 0, 2, 64);
    (a2, c) <@ MLKEMInverseView.layer(a1, c, 4, 32);
    (a3, c) <@ MLKEMInverseView.layer(a2, c, 8, 16);
    (a4, c) <@ MLKEMInverseView.layer(a3, c, 16, 8);
    (a5, c) <@ MLKEMInverseView.layer(a4, c, 32, 4);
    (a6, c) <@ MLKEMInverseView.layer(a5, c, 64, 2);
    (a7, c) <@ MLKEMInverseView.layer(a6, c, 128, 1);
    out <@ MLKEMInverseView.scale(a7);
    return ([a0; a1; a2; a3; a4; a5; a6; a7], out);
  }
}.

lemma view_trace_equiv :
  equiv [MLKEMInverseView.full ~ MLKEMInverseTrace.full_trace : ={rp} ==> res{1} = res{2}.`2].
proof.
proc.
call (_ : ={rp} ==> ={res}); first by sim.
do 7! (call (_ : ={rp, zetasctr, len, blocks} ==> ={res}); first by sim).
by auto.
qed.

op final_bound (a : BArray512.t) = forall i, 0 <= i < 256 => -3329 <= observe a i < 3329.
op normalized (a out : BArray512.t) =
  forall i, 0 <= i < 256 => observe out i %% 3329 = (observe a i * 512) %% 3329.
op scale_prefix (ap a : BArray512.t) (stop : int) =
  (forall i, 0 <= i < stop => -3329 <= observe a i < 3329 /\
    observe a i %% 3329 = (observe ap i * 512) %% 3329) /\
  (forall i, stop <= i < 256 => observe a i = observe ap i).

lemma final_twiddle : W16.to_sint (BArray256.get16 R2Target.jzetas_inv 127) = 1441.
proof.
rewrite /R2Target.jzetas_inv BArray256.get16_of_list16 1:// /=.
by rewrite W16.of_sintK /W16.smod /=.
qed.

lemma scale_functional (ap : BArray512.t) : output_bound ap =>
  hoare [MLKEMInverseView.scale : rp = ap ==> final_bound res /\ normalized ap res].
proof.
move=> Ha; proc.
while (0 <= j <= 256 /\ zeta_0 = BArray256.get16 R2Target.jzetas_inv 127 /\ scale_prefix ap rp j);
  last first.
+ auto => />.
  split; first smt().
  move=> j0 rp0 Hexit Hj0 Hj1 Hdone Hkeep.
  split.
  - move=> i Hi; have [Hb _] := Hdone i _; first smt().
    exact Hb.
  move=> i Hi; have [_ Hc] := Hdone i _; first smt().
  exact Hc.
wp; ecall (fqmul_exact (W16.to_sint t) (W16.to_sint zeta_0)).
wp; skip => /> &hr Hj0 Hj1 Hdone Hkeep Hloop t0 Ht.
have Hj : 0 <= j{hr} < 256 by smt().
have Ej := Hkeep j{hr} _; first smt().
have Hin : -6658 <= observe rp{hr} j{hr} < 6658.
+ rewrite Ej; have := Ha j{hr} Hj; rewrite /bounded //.
have [Hb Hc] := final_multiply (observe rp{hr} j{hr}) Hin.
have Et : W16.to_sint t0 = red (observe rp{hr} j{hr} * 1441).
+ by rewrite Ht final_twiddle /observe.
split; first smt().
split.
+ move=> i Hi0 Hi1.
  rewrite /observe get_set16 1:/#.
  case (j{hr} = i) => Eji.
  - rewrite -Eji /= Et.
    split; first smt().
    by rewrite Hc Ej /observe.
  have [Hb' Hc'] := Hdone i _; first smt().
  by move: Hb' Hc'; rewrite /observe => Hb' Hc'; split; [smt() | exact Hc'].
move=> i Hi0 Hi1.
rewrite /observe get_set16 1:/# ifF 1:/#.
move: (Hkeep i _); [smt() | by rewrite /observe].
qed.

lemma scale_lossless : islossless MLKEMInverseView.scale.
proof.
proc.
while (0 <= j <= 256) (256 - j); last by auto => />; smt().
move=> remaining.
wp; call fqmul_lossless.
by auto => />; smt().
qed.

lemma scale_call (ap : BArray512.t) :
  hoare [MLKEMInverseView.scale : rp = ap /\ output_bound ap ==> final_bound res /\ normalized ap res].
proof.
case (output_bound ap) => H; last by exfalso => /#.
by conseq (scale_functional ap H) => /#.
qed.

op full_relation (ap : BArray512.t) (trace : BArray512.t list) (out : BArray512.t) =
  size trace = 8 /\
  nth witness trace 0 = ap /\
  Shared.stage (nth witness trace 0) (nth witness trace 1) 2 64 (roots 0) /\
  Shared.stage (nth witness trace 1) (nth witness trace 2) 4 32 (roots 64) /\
  Shared.stage (nth witness trace 2) (nth witness trace 3) 8 16 (roots 96) /\
  Shared.stage (nth witness trace 3) (nth witness trace 4) 16 8 (roots 112) /\
  Shared.stage (nth witness trace 4) (nth witness trace 5) 32 4 (roots 120) /\
  Shared.stage (nth witness trace 5) (nth witness trace 6) 64 2 (roots 124) /\
  Shared.stage (nth witness trace 6) (nth witness trace 7) 128 1 (roots 126) /\
  final_bound out /\
  normalized (nth witness trace 7) out.

lemma trace_functional (ap : BArray512.t) : input_bound ap =>
  hoare [MLKEMInverseTrace.full_trace : rp = ap ==> full_relation ap res.`1 res.`2].
proof.
move=> Hi; proc.
seq 1 : (a0 = ap /\ input_bound a0); first by auto.
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ output_bound a1 /\ c = 64).
+ by ecall (layer0_call a0); skip => />; smt().
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ Shared.stage a1 a2 4 32 (roots 64) /\ output_bound a2 /\ c = 96).
+ by ecall (layer1_call a1); skip => />; smt().
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ Shared.stage a1 a2 4 32 (roots 64) /\ Shared.stage a2 a3 8 16 (roots 96) /\ output_bound a3 /\ c = 112).
+ by ecall (layer2_call a2); skip => />; smt().
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ Shared.stage a1 a2 4 32 (roots 64) /\ Shared.stage a2 a3 8 16 (roots 96) /\ Shared.stage a3 a4 16 8 (roots 112) /\ output_bound a4 /\ c = 120).
+ by ecall (layer3_call a3); skip => />; smt().
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ Shared.stage a1 a2 4 32 (roots 64) /\ Shared.stage a2 a3 8 16 (roots 96) /\ Shared.stage a3 a4 16 8 (roots 112) /\ Shared.stage a4 a5 32 4 (roots 120) /\ output_bound a5 /\ c = 124).
+ by ecall (layer4_call a4); skip => />; smt().
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ Shared.stage a1 a2 4 32 (roots 64) /\ Shared.stage a2 a3 8 16 (roots 96) /\ Shared.stage a3 a4 16 8 (roots 112) /\ Shared.stage a4 a5 32 4 (roots 120) /\ Shared.stage a5 a6 64 2 (roots 124) /\ output_bound a6 /\ c = 126).
+ by ecall (layer5_call a5); skip => />; smt().
seq 1 : (a0 = ap /\ Shared.stage a0 a1 2 64 (roots 0) /\ Shared.stage a1 a2 4 32 (roots 64) /\ Shared.stage a2 a3 8 16 (roots 96) /\ Shared.stage a3 a4 16 8 (roots 112) /\ Shared.stage a4 a5 32 4 (roots 120) /\ Shared.stage a5 a6 64 2 (roots 124) /\ Shared.stage a6 a7 128 1 (roots 126) /\ output_bound a7 /\ c = 127).
+ by ecall (layer6_call a6); skip => />; smt().
ecall (scale_call a7); skip => />; smt().
qed.

lemma actual_inverse_trace (ap : BArray512.t) : input_bound ap =>
  hoare [R2Target.M._poly_invntt : rp = ap ==> exists trace, full_relation ap trace res].
proof.
move=> Hi.
conseq MLKEMInverseSource.actual_inverse_equiv
  (_ : rp = ap ==> exists trace, full_relation ap trace res) => //.
+ by move=> &1 H; exists rp{1}.
conseq view_trace_equiv (trace_functional ap Hi) => //.
+ by move=> &1 H; exists rp{1}.
by move=> &1 &2 -> H; exists res{2}.`1.
qed.

lemma shl1 (x : int) : x `<<` 1 = 2 * x.
proof. by rewrite /(`<<`) /=; ring. qed.

op pow2len (len : int) =
  len = 2 \/ len = 4 \/ len = 8 \/ len = 16 \/ len = 32 \/ len = 64 \/ len = 128 \/ len = 256.

lemma actual_inverse_lossless : islossless R2Target.M._poly_invntt.
proof.
proc.
while (0 <= j <= 256) (256 - j).
+ move=> remaining; wp; call fqmul_lossless; by auto => />; smt().
wp.
while (pow2len len) (256 - len).
+ move=> remaining.
  wp.
  while (0 <= start /\ 2 <= len <= 128) (256 + len - start).
  - move=> r2.
    wp.
    while (start <= j <= cmp /\ cmp = start + len /\ 1 <= len) (cmp - j).
    * move=> r3; wp; call fqmul_lossless; wp; call barrett_lossless; by auto => />; smt().
    by auto => />; smt().
  auto => /> &hr Hp Hlt.
  split; first by move: Hp; rewrite /pow2len; smt().
  move=> start0; rewrite shl1.
  split; first smt().
  by move: Hp Hlt; rewrite /pow2len; smt().
by auto => />; smt().
qed.

lemma actual_inverse_total (ap : BArray512.t) : input_bound ap =>
  phoare [R2Target.M._poly_invntt : rp = ap ==> exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hi.
by conseq actual_inverse_lossless (actual_inverse_trace ap Hi) => /#.
qed.
