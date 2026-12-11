(* M20 R3 adapter: composition of the NTRU+768 ref inverse NTT: copy, five
   radix-2 stages (frozen InverseBufferContract), the radix-3 stage and the
   final stage (core extension MixedInverse forms), transported to r3_invntt. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 R3Target NTRUInverseArithmetic NTRUInverseRadix2Common NTRUInverseRadix2Stage.
require import NTRUInverseStage4.
require import NTRUInverseStage8.
require import NTRUInverseStage16.
require import NTRUInverseStage32.
require import NTRUInverseStage64.
require import NTRUInverseRadix3 NTRUInverseFinal.
import Ring.IntID IntOrder.

lemma copy_functional (A0 : BArray1536.t) :
  hoare [R3Target.M.inv____invntt_copy : ap = A0 ==> forall j, 0 <= j < 768 => observe res j = observe A0 j].
proof.
proc.
while (ap = A0 /\ 0 <= W64.to_uint i <= 768 /\ forall j, 0 <= j < W64.to_uint i => observe rp j = observe A0 j).
+ auto => /> &hr H0 H1 Hpre Hlt.
  have Hi : W64.to_uint i{hr} < 768 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#.
  split; first smt().
  move=> j Hj0 Hj1; rewrite /observe get_set16 1:/#.
  case (W64.to_uint i{hr} = j) => E; first by rewrite E.
  by have := Hpre j _; [smt() | rewrite /observe].
auto => /> &hr.
split; first smt().
move=> i rp Hexit H0 H1 Hpre j Hj0 Hj1.
have Ei : W64.to_uint i = 768 by move: Hexit; rewrite ultE uint_small; smt().
by apply Hpre; smt().
qed.

lemma copy_lossless : islossless R3Target.M.inv____invntt_copy.
proof.
proc; while true (768 - W64.to_uint i).
+ move=> r; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 768 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt(W64.to_uint_cmp).
qed.

lemma stage4_lossless : islossless R3Target.M.inv__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_4.
proof. proc; do! (call block4_lossless); by auto. qed.

lemma stage8_lossless : islossless R3Target.M.inv__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_8.
proof. proc; do! (call block8_lossless); by auto. qed.

lemma stage16_lossless : islossless R3Target.M.inv__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_16.
proof. proc; do! (call block16_lossless); by auto. qed.

lemma stage32_lossless : islossless R3Target.M.inv__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_32.
proof. proc; do! (call block32_lossless); by auto. qed.

lemma stage64_lossless : islossless R3Target.M.inv__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_64.
proof. proc; do! (call block64_lossless); by auto. qed.

lemma radix3_lossless : islossless R3Target.M.inv__Radix3__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix3.
proof.
proc.
while true (512 - W64.to_uint i).
+ move=> r; wp; do 3! (call (_ : true ==> true); [by proc; auto | call (_ : true ==> true); [by proc; auto | wp]]).
  auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 512 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
wp; while true (128 - W64.to_uint i).
+ move=> r; wp; do 3! (call (_ : true ==> true); [by proc; auto | call (_ : true ==> true); [by proc; auto | wp]]).
  auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 128 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
auto => /> i; split; first by move=> Hv; rewrite ultE uint_small //; smt(W64.to_uint_cmp).
by move=> _ i0 Hv; rewrite ultE uint_small //; smt(W64.to_uint_cmp).
qed.

lemma final_lossless : islossless R3Target.M.inv__Final__jade_ntruplus_ntruplus768_amd64_ref_invntt_final.
proof.
proc.
while true (384 - W64.to_uint i).
+ move=> r; wp; do 3! (call (_ : true ==> true); [by proc; auto | call (_ : true ==> true); [by proc; auto | wp]]).
  auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 384 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt(W64.to_uint_cmp).
qed.

lemma stage4_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_4 : rp = ap /\ input_bound ap ==> Shared.stage ap res 4 96 roots4 /\ input_bound res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (stage4_functional ap H) => /#.
qed.

lemma stage8_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_8 : rp = ap /\ input_bound ap ==> Shared.stage ap res 8 48 roots8 /\ input_bound res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (stage8_functional ap H) => /#.
qed.

lemma stage16_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_16 : rp = ap /\ input_bound ap ==> Shared.stage ap res 16 24 roots16 /\ input_bound res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (stage16_functional ap H) => /#.
qed.

lemma stage32_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_32 : rp = ap /\ input_bound ap ==> Shared.stage ap res 32 12 roots32 /\ input_bound res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (stage32_functional ap H) => /#.
qed.

lemma stage64_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_64 : rp = ap /\ input_bound ap ==> Shared.stage ap res 64 6 roots64 /\ input_bound res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (stage64_functional ap H) => /#.
qed.

lemma radix3_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Radix3__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix3 : rp = ap /\ input_bound ap ==> tern_post ap res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (radix3_functional ap H) => /#.
qed.

lemma final_call (ap : BArray1536.t) :
  hoare [R3Target.M.inv__Final__jade_ntruplus_ntruplus768_amd64_ref_invntt_final : rp = ap /\ fin_input ap ==> forall k, 0 <= k < 384 => fin_ok ap res k].
proof.
case (fin_input ap) => H; last by exfalso => /#.
by conseq (final_functional ap H) => /#.
qed.

lemma tern_fin (ap rp : BArray1536.t) : tern_post ap rp => fin_input rp.
proof.
move=> [H0 H1] j Hj.
case (j < 384) => Hlo.
+ have := H0 (j %% 128) _; first smt().
  rewrite /tern_ok => [#] B0 B1 B2 B3 B4 B5 _.
  case (j < 128) => ?; first by move: B0 B1; rewrite (_ : 0 + j %% 128 = j) 1:/#; smt().
  case (j < 256) => ?; first by move: B2 B3; rewrite (_ : 0 + j %% 128 + 128 = j) 1:/#; smt().
  by move: B4 B5; rewrite (_ : 0 + j %% 128 + 256 = j) 1:/#; smt().
have := H1 (j %% 128) _; first smt().
rewrite /tern_ok => [#] B0 B1 B2 B3 B4 B5 _.
case (j < 512) => ?; first by move: B0 B1; rewrite (_ : 384 + j %% 128 = j) 1:/#; smt().
case (j < 640) => ?; first by move: B2 B3; rewrite (_ : 384 + j %% 128 + 128 = j) 1:/#; smt().
by move: B4 B5; rewrite (_ : 384 + j %% 128 + 256 = j) 1:/#; smt().
qed.

op copied (A a : BArray1536.t) = forall j, 0 <= j < 768 => observe a j = observe A j.

module NTRUInverseTrace = {
  proc full(rp:BArray1536.t, ap:BArray1536.t) : BArray1536.t list * BArray1536.t = {
    var a0,a1,a2,a3,a4,a5,a6,a7:BArray1536.t;
    a0 <@ R3Target.M.inv____invntt_copy(rp, ap);
    a1 <@ R3Target.M.inv__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_4(a0);
    a2 <@ R3Target.M.inv__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_8(a1);
    a3 <@ R3Target.M.inv__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_16(a2);
    a4 <@ R3Target.M.inv__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_32(a3);
    a5 <@ R3Target.M.inv__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_64(a4);
    a6 <@ R3Target.M.inv__Radix3__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix3(a5);
    a7 <@ R3Target.M.inv__Final__jade_ntruplus_ntruplus768_amd64_ref_invntt_final(a6);
    return ([a0; a1; a2; a3; a4; a5; a6; a7], a7);
  }
}.

op full_relation (A : BArray1536.t) (tr : BArray1536.t list) (out : BArray1536.t) =
  size tr = 8 /\ copied A (nth witness tr 0) /\
  Shared.stage (nth witness tr 0) (nth witness tr 1) 4 96 roots4 /\
  Shared.stage (nth witness tr 1) (nth witness tr 2) 8 48 roots8 /\
  Shared.stage (nth witness tr 2) (nth witness tr 3) 16 24 roots16 /\
  Shared.stage (nth witness tr 3) (nth witness tr 4) 32 12 roots32 /\
  Shared.stage (nth witness tr 4) (nth witness tr 5) 64 6 roots64 /\
  tern_post (nth witness tr 5) (nth witness tr 6) /\
  (forall k, 0 <= k < 384 => fin_ok (nth witness tr 6) (nth witness tr 7) k) /\
  nth witness tr 7 = out.

lemma trace_functional (A : BArray1536.t) : input_bound A =>
  hoare [NTRUInverseTrace.full : ap = A ==> full_relation A res.`1 res.`2].
proof.
move=> HA.
proc.
seq 1 : (copied A a0 /\ input_bound a0).
+ ecall (copy_functional A); skip => /> r Hr.
  by move=> j Hj; rewrite /bounded Hr //; apply HA.
seq 1 : (copied A a0 /\ Shared.stage a0 a1 4 96 roots4 /\ input_bound a1).
+ by ecall (stage4_call a0); skip => />.
seq 1 : (copied A a0 /\ Shared.stage a0 a1 4 96 roots4 /\ Shared.stage a1 a2 8 48 roots8 /\ input_bound a2).
+ by ecall (stage8_call a1); skip => />.
seq 1 : (copied A a0 /\ Shared.stage a0 a1 4 96 roots4 /\ Shared.stage a1 a2 8 48 roots8 /\ Shared.stage a2 a3 16 24 roots16 /\ input_bound a3).
+ by ecall (stage16_call a2); skip => />.
seq 1 : (copied A a0 /\ Shared.stage a0 a1 4 96 roots4 /\ Shared.stage a1 a2 8 48 roots8 /\ Shared.stage a2 a3 16 24 roots16 /\ Shared.stage a3 a4 32 12 roots32 /\ input_bound a4).
+ by ecall (stage32_call a3); skip => />.
seq 1 : (copied A a0 /\ Shared.stage a0 a1 4 96 roots4 /\ Shared.stage a1 a2 8 48 roots8 /\ Shared.stage a2 a3 16 24 roots16 /\ Shared.stage a3 a4 32 12 roots32 /\ Shared.stage a4 a5 64 6 roots64 /\ input_bound a5).
+ by ecall (stage64_call a4); skip => />.
seq 1 : (copied A a0 /\ Shared.stage a0 a1 4 96 roots4 /\ Shared.stage a1 a2 8 48 roots8 /\ Shared.stage a2 a3 16 24 roots16 /\ Shared.stage a3 a4 32 12 roots32 /\ Shared.stage a4 a5 64 6 roots64 /\ tern_post a5 a6).
+ by ecall (radix3_call a5); skip => />.
ecall (final_call a6); skip => /> &hr C S0 S1 S2 S3 S4 T0 T1.
have Ht : tern_post a5{hr} a6{hr} by split.
split; first exact (tern_fin _ _ Ht).
move=> _ r Hr.
by split; [split; [move=> k Hk0 Hk1; apply T0 | move=> k Hk0 Hk1; apply T1] | move=> k Hk0 Hk1; apply Hr]; smt().
qed.

lemma actual_trace_equiv :
  equiv [R3Target.M.r3_invntt ~ NTRUInverseTrace.full : ={rp, ap} ==> res{1} = res{2}.`2].
proof.
proc; inline R3Target.M.inv__jade_ntruplus_ntruplus768_amd64_ref_invntt.
wp.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp} ==> ={res}); first by sim.
call (_ : ={rp, ap} ==> ={res}); first by sim.
by auto.
qed.

lemma actual_inverse_trace (A : BArray1536.t) : input_bound A =>
  hoare [R3Target.M.r3_invntt : ap = A ==> exists tr, full_relation A tr res].
proof.
move=> HA.
conseq actual_trace_equiv (trace_functional A HA) => //.
+ by move=> &1 H; exists (rp{1}, ap{1}).
by move=> &1 &2 -> H; exists res{2}.`1.
qed.

lemma actual_inverse_lossless : islossless R3Target.M.r3_invntt.
proof.
proc; inline R3Target.M.inv__jade_ntruplus_ntruplus768_amd64_ref_invntt.
wp; call final_lossless; call radix3_lossless.
call stage64_lossless; call stage32_lossless; call stage16_lossless; call stage8_lossless; call stage4_lossless.
call copy_lossless.
by auto.
qed.

lemma actual_inverse_total (A : BArray1536.t) : input_bound A =>
  phoare [R3Target.M.r3_invntt : ap = A ==> exists tr, full_relation A tr res] = 1%r.
proof.
move=> HA.
by conseq actual_inverse_lossless (actual_inverse_trace A HA) => /#.
qed.
