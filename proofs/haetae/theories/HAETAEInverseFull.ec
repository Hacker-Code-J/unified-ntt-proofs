(* M20 R1 adapter: composition of the eight HAETAE inverse layers and the
   final scaling loop into an explicit trace relation, transported to the
   original _poly_invntt by HAETAEInverseSource. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyProductTarget HAETAEInverseArithmetic.
require import HAETAEInverseView HAETAEInverseLayer Radix2ButterflyAlgebra.
require import HAETAEInverseInstances.
require HAETAEInverseSource.
import Ring.IntID IntOrder.

module HAETAEInverseTrace = {
  proc full_trace(rp:BArray1024.t) : BArray1024.t list * BArray1024.t = {
    var a0,a1,a2,a3,a4,a5,a6,a7,a8,out:BArray1024.t;
    var c:int;
    a0 <- rp;
    (a1, c) <@ HAETAEInverseView.layer(a0, 0, 1, 128);
    (a2, c) <@ HAETAEInverseView.layer(a1, c, 2, 64);
    (a3, c) <@ HAETAEInverseView.layer(a2, c, 4, 32);
    (a4, c) <@ HAETAEInverseView.layer(a3, c, 8, 16);
    (a5, c) <@ HAETAEInverseView.layer(a4, c, 16, 8);
    (a6, c) <@ HAETAEInverseView.layer(a5, c, 32, 4);
    (a7, c) <@ HAETAEInverseView.layer(a6, c, 64, 2);
    (a8, c) <@ HAETAEInverseView.layer(a7, c, 128, 1);
    out <@ HAETAEInverseView.scale(a8);
    return ([a0; a1; a2; a3; a4; a5; a6; a7; a8], out);
  }
}.

lemma view_trace_equiv :
  equiv [HAETAEInverseView.full ~ HAETAEInverseTrace.full_trace :
    ={rp} ==> res{1} = res{2}.`2].
proof.
proc.
call (_ : ={rp} ==> ={res}); first by sim.
do 8! (call (_ : ={rp, zetasctr, len, blocks} ==> ={res}); first by sim).
by auto.
qed.

(* ---------------- final scaling loop ---------------- *)
op scale_input_bound (a : BArray1024.t) =
  forall i, 0 <= i < 256 => -2147483648 < observe a i < 2147483648.
op output_bound (a : BArray1024.t) =
  forall i, 0 <= i < 256 => -q <= observe a i < q.
op normalized (a out : BArray1024.t) =
  forall i, 0 <= i < 256 => observe out i %% q = (observe a i * 3836) %% q.
op scale_prefix (ap a : BArray1024.t) (stop : int) =
  (forall i, 0 <= i < stop => -q <= observe a i < q /\
    observe a i %% q = (observe ap i * 3836) %% q) /\
  (forall i, stop <= i < 256 => observe a i = observe ap i).

lemma final_twiddle : W32.to_sint (BArray1024.get32 HpolyProductTarget.jzetas_inv 255) = -29720.
proof.
rewrite /HpolyProductTarget.jzetas_inv BArray1024.get32_of_list32 1:// /=.
by rewrite W32.of_sintK /W32.smod /=.
qed.

lemma scale_functional (ap : BArray1024.t) : scale_input_bound ap =>
  hoare [HAETAEInverseView.scale : rp = ap ==> output_bound res /\ normalized ap res].
proof.
move=> Ha; proc.
while (0 <= j <= 256 /\ zeta_0 = BArray1024.get32 HpolyProductTarget.jzetas_inv 255 /\
       scale_prefix ap rp j); last first.
+ auto => />.
  split; first smt().
  move=> j0 rp0 Hexit Hj0 Hj1 Hdone Hkeep.
  have Ej : j0 = 256 by smt().
  split.
  - move=> i Hi; have [Hb _] := Hdone i _; first smt().
    exact Hb.
  move=> i Hi; have [_ Hc] := Hdone i _; first smt().
  exact Hc.
wp; ecall (fqmul_exact (W32.to_sint zeta_0) (W32.to_sint coeff)).
wp; skip => /> &hr Hj0 Hj1 Hdone Hkeep Hloop t Ht.
have Hj : 0 <= j{hr} < 256 by smt().
have Ej := Hkeep j{hr} _; first smt().
have Hin : -2147483648 < observe rp{hr} j{hr} < 2147483648.
+ rewrite Ej; apply Ha; exact Hj.
have [Hb Hc] := final_multiply_correct (observe rp{hr} j{hr}) Hin.
have Et : W32.to_sint t = red ((-29720) * observe rp{hr} j{hr}).
+ by rewrite Ht final_twiddle /observe.
split; first smt().
split.
+ move=> i Hi0 Hi1.
  rewrite /observe get_set32 1:/#.
  case (j{hr} = i) => Eji.
  - rewrite -Eji /= Et.
    split; first smt().
    by rewrite Hc Ej /observe.
  have [Hb' Hc'] := Hdone i _; first smt().
  by move: Hb' Hc'; rewrite /observe => Hb' Hc'; split; [smt() | exact Hc'].
move=> i Hi0 Hi1.
rewrite /observe get_set32 1:/# ifF 1:/#.
move: (Hkeep i _); [smt() | by rewrite /observe].
qed.

lemma scale_lossless : islossless HAETAEInverseView.scale.
proof.
proc.
while (0 <= j <= 256) (256 - j); last by auto => />; smt().
move=> remaining.
wp; call fqmul_lossless.
by auto => />; smt().
qed.

lemma scale_call (ap : BArray1024.t) :
  hoare [HAETAEInverseView.scale : rp = ap /\ scale_input_bound ap ==>
    output_bound res /\ normalized ap res].
proof.
case (scale_input_bound ap) => H; last by exfalso => /#.
by conseq (scale_functional ap H) => /#.
qed.

lemma final_bound_seam (a : BArray1024.t) : Layer7.output_bound a => scale_input_bound a.
proof.
rewrite /Layer7.output_bound /Layer7.output_before /Layer7.bounded /Layer7.output_limit
  /scale_input_bound /=.
move=> H i Hi; have := H i Hi; smt().
qed.

(* ---------------- trace relation ---------------- *)
op input_bound = Layer0.input_bound.

op full_relation (ap : BArray1024.t) (trace : BArray1024.t list) (out : BArray1024.t) =
  size trace = 9 /\
  nth witness trace 0 = ap /\
  Layer0.Shared.stage (nth witness trace 0) (nth witness trace 1) 1 128 (roots 0) /\
  Layer1.Shared.stage (nth witness trace 1) (nth witness trace 2) 2 64 (roots 128) /\
  Layer2.Shared.stage (nth witness trace 2) (nth witness trace 3) 4 32 (roots 192) /\
  Layer3.Shared.stage (nth witness trace 3) (nth witness trace 4) 8 16 (roots 224) /\
  Layer4.Shared.stage (nth witness trace 4) (nth witness trace 5) 16 8 (roots 240) /\
  Layer5.Shared.stage (nth witness trace 5) (nth witness trace 6) 32 4 (roots 248) /\
  Layer6.Shared.stage (nth witness trace 6) (nth witness trace 7) 64 2 (roots 252) /\
  Layer7.Shared.stage (nth witness trace 7) (nth witness trace 8) 128 1 (roots 254) /\
  output_bound out /\
  normalized (nth witness trace 8) out.

lemma trace_functional (ap : BArray1024.t) : input_bound ap =>
  hoare [HAETAEInverseTrace.full_trace : rp = ap ==> full_relation ap res.`1 res.`2].
proof.
move=> Hi; proc.
seq 1 : (a0 = ap /\ Layer0.input_bound a0); first by auto.
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer0.output_bound a1 /\ c = 128).
+ by ecall (layer0_call a0); skip => />.
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer1.output_bound a2 /\ c = 192).
+ by ecall (layer1_call a1); skip => />; smt(bound_seam_0).
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer2.Shared.stage a2 a3 4 32 (roots 192) /\ Layer2.output_bound a3 /\ c = 224).
+ by ecall (layer2_call a2); skip => />; smt(bound_seam_1).
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer2.Shared.stage a2 a3 4 32 (roots 192) /\ Layer3.Shared.stage a3 a4 8 16 (roots 224) /\ Layer3.output_bound a4 /\ c = 240).
+ by ecall (layer3_call a3); skip => />; smt(bound_seam_2).
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer2.Shared.stage a2 a3 4 32 (roots 192) /\ Layer3.Shared.stage a3 a4 8 16 (roots 224) /\ Layer4.Shared.stage a4 a5 16 8 (roots 240) /\ Layer4.output_bound a5 /\ c = 248).
+ by ecall (layer4_call a4); skip => />; smt(bound_seam_3).
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer2.Shared.stage a2 a3 4 32 (roots 192) /\ Layer3.Shared.stage a3 a4 8 16 (roots 224) /\ Layer4.Shared.stage a4 a5 16 8 (roots 240) /\ Layer5.Shared.stage a5 a6 32 4 (roots 248) /\ Layer5.output_bound a6 /\ c = 252).
+ by ecall (layer5_call a5); skip => />; smt(bound_seam_4).
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer2.Shared.stage a2 a3 4 32 (roots 192) /\ Layer3.Shared.stage a3 a4 8 16 (roots 224) /\ Layer4.Shared.stage a4 a5 16 8 (roots 240) /\ Layer5.Shared.stage a5 a6 32 4 (roots 248) /\ Layer6.Shared.stage a6 a7 64 2 (roots 252) /\ Layer6.output_bound a7 /\ c = 254).
+ by ecall (layer6_call a6); skip => />; smt(bound_seam_5).
seq 1 : (a0 = ap /\ Layer0.Shared.stage a0 a1 1 128 (roots 0) /\ Layer1.Shared.stage a1 a2 2 64 (roots 128) /\ Layer2.Shared.stage a2 a3 4 32 (roots 192) /\ Layer3.Shared.stage a3 a4 8 16 (roots 224) /\ Layer4.Shared.stage a4 a5 16 8 (roots 240) /\ Layer5.Shared.stage a5 a6 32 4 (roots 248) /\ Layer6.Shared.stage a6 a7 64 2 (roots 252) /\ Layer7.Shared.stage a7 a8 128 1 (roots 254) /\ Layer7.output_bound a8 /\ c = 255).
+ by ecall (layer7_call a7); skip => />; smt(bound_seam_6).
ecall (scale_call a8); skip => />; smt(final_bound_seam).
qed.

lemma actual_inverse_trace (ap : BArray1024.t) : input_bound ap =>
  hoare [HpolyProductTarget.M._poly_invntt : rp = ap ==>
    exists trace, full_relation ap trace res].
proof.
move=> Hi.
conseq HAETAEInverseSource.actual_inverse_equiv
  (_ : rp = ap ==> exists trace, full_relation ap trace res) => //.
+ by move=> &1 H; exists rp{1}.
conseq view_trace_equiv (trace_functional ap Hi) => //.
+ by move=> &1 H; exists rp{1}.
by move=> &1 &2 -> H; exists res{2}.`1.
qed.

lemma shl1 (x : int) : x `<<` 1 = 2 * x.
proof. by rewrite /(`<<`) /=; ring. qed.

op pow2len (len : int) =
  len = 1 \/ len = 2 \/ len = 4 \/ len = 8 \/ len = 16 \/ len = 32 \/
  len = 64 \/ len = 128 \/ len = 256.

lemma actual_inverse_lossless : islossless HpolyProductTarget.M._poly_invntt.
proof.
proc.
while (0 <= j <= 256) (256 - j).
+ move=> remaining; wp; call fqmul_lossless; by auto => />; smt().
wp.
while (pow2len len) (256 - len).
+ move=> remaining.
  wp.
  while (0 <= start /\ 1 <= len <= 128) (256 + len - start).
  - move=> r2.
    wp.
    while (start <= j <= cmp /\ cmp = start + len /\ 1 <= len) (cmp - j).
    * move=> r3; wp; call fqmul_lossless; by auto => />; smt().
    by auto => />; smt().
  auto => /> &hr Hp Hlt.
  split; first by move: Hp; rewrite /pow2len; smt().
  move=> start0; rewrite shl1.
  split; first smt().
  by move: Hp Hlt; rewrite /pow2len; smt().
by auto => />; smt().
qed.

lemma actual_inverse_total (ap : BArray1024.t) : input_bound ap =>
  phoare [HpolyProductTarget.M._poly_invntt : rp = ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hi.
by conseq actual_inverse_lossless (actual_inverse_trace ap Hi) => /#.
qed.

(* ---------------- integer stage views ---------------- *)
lemma stage_integer (width count counter : int) (a b : BArray1024.t)
    (stage : BArray1024.t -> BArray1024.t -> int -> int -> (int -> int) -> bool) :
  (forall a b, stage a b width count (roots counter) =>
     forall block k, 0 <= block < count => 0 <= k < width =>
       observe b (2 * width * block + k) %% q =
         ((observe a (2 * width * block + k) + observe a (2 * width * block + width + k)) * 1) %% q /\
       observe b (2 * width * block + width + k) %% q =
         ((observe a (2 * width * block + k) - observe a (2 * width * block + width + k)) *
          roots counter block) %% q) =>
  stage a b width count (roots counter) =>
  inverse_stage q 1 width count (roots counter) (observe a) (observe b).
proof.
move=> Hs H block k Hb Hk.
have [Hl Hr] := Hs a b H block k Hb Hk.
rewrite /inverse_pair /=; split; first by move: Hl; rewrite mulr1.
by rewrite Hr mulrC.
qed.
