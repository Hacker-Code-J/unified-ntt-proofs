(* M20 R3b adapter: the pinned M11 forward model (W16.t Array768.t, old array
   model) and the fresh R3Target forward (BArray1536, barray model) are the
   same NTRU+768 ref source; this file relates them through a representation
   map so the unchanged M11 forward theorem applies to r3_ntt. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import Array768 BArray1536 R3Target NTRUInverseRadix2Common NTRUInverseRadix3.
require NTRUPlus768NTT.

op rep (b : BArray1536.t) : W16.t Array768.t = Array768.init (fun j => BArray1536.get16 b j).

lemma rep_get (b : BArray1536.t) (j : int) : 0 <= j < 768 => (rep b).[j] = BArray1536.get16 b j.
proof. by move=> Hj; rewrite /rep Array768.initiE. qed.

lemma rep_set (b : BArray1536.t) (j : int) (v : W16.t) : 0 <= j < 768 =>
  rep (BArray1536.set16 b j v) = (rep b).[j <- v].
proof.
move=> Hj; apply Array768.tP => k Hk.
by rewrite Array768.get_setE // !rep_get // get_set16 // (eq_sym j k).
qed.

lemma rep_setd (b : BArray1536.t) (j : int) (v : W16.t) : 0 <= j < 768 =>
  rep (BArray1536.set16d b (2 * j) v) = (rep b).[j <- v].
proof. by move=> Hj; have := rep_set b j v Hj. qed.

lemma rep_getd (b : BArray1536.t) (j : int) : 0 <= j < 768 => (rep b).[j] = BArray1536.get16d b (2 * j).
proof. by move=> Hj; have := rep_get b j Hj. qed.

lemma w64_inc1 (i : W64.t) : W64.to_uint i < 1024 => W64.to_uint (i + W64.one) = W64.to_uint i + 1.
proof.
move=> Hi.
have O : W64.to_uint W64.one = 1 by rewrite (_ : W64.one = W64.of_int 1) // W64.to_uint1.
have := W64.to_uintD_small i W64.one _; first by rewrite O; smt(W64.to_uint_cmp).
by rewrite O.
qed.

lemma stage1_equiv :
  equiv [R3Target.M.fwd__Stage1__jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 ~
         NTRUPlus768NTT.M.stage1__jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 :
         rep rp{1} = rp{2} /\ rep ap{1} = ap{2} ==> rep res{1} = res{2}].
proof.
proc.
while (={i} /\ rep rp{1} = rp{2} /\ rep ap{1} = ap{2} /\ 0 <= W64.to_uint i{1} <= 384).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  auto => /> &1 &2 H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < 384 by move: Hlt; rewrite ultE uint_small.
  have E : W64.to_uint (i{2} + W64.of_int 384) = W64.to_uint i{2} + 384.
  + by rewrite W64.to_uintD_small uint_small //; smt(W64.to_uint_cmp).
  rewrite E !rep_getd 1,2:/# /=.
  move=> r; rewrite rep_setd 1:/# rep_setd 1:/# w64_inc1 1:/#.
  smt().
by auto => />.
qed.

lemma radix3_equiv :
  equiv [R3Target.M.fwd__Radix3__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 ~
         NTRUPlus768NTT.M.radix3__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
         rep rp{1} = rp{2} ==> rep res{1} = res{2}].
proof.
proc.
while (={i} /\ rep rp{1} = rp{2} /\ 384 <= W64.to_uint i{1} <= 512).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  auto => /> &1 &2 H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < 512 by move: Hlt; rewrite ultE uint_small.
  rewrite (w64_add _ 128) 1,2:/# (w64_add _ 256) 1,2:/# !rep_getd 1..3:/# /=.
  move=> r0 r1 r2.
  by rewrite !rep_setd 1..3:/# w64_inc1 1:/#; smt().
wp.
while (={i} /\ rep rp{1} = rp{2} /\ 0 <= W64.to_uint i{1} <= 128).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  auto => /> &1 &2 H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < 128 by move: Hlt; rewrite ultE uint_small.
  rewrite (w64_add _ 128) 1,2:/# (w64_add _ 256) 1,2:/# !rep_getd 1..3:/# /=.
  move=> r0 r1 r2.
  by rewrite !rep_setd 1..3:/# w64_inc1 1:/#; smt().
by auto => />; smt(uint_small).
qed.

lemma block64_equiv :
  equiv [R3Target.M.fwd__Radix2_64____radix2_64_block ~
         NTRUPlus768NTT.M.radix2_64____radix2_64_block :
         ={base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 128 <= 768 ==>
         rep res{1} = res{2}].
proof.
proc.
while (={i, stop, base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 128 <= 768 /\
       W64.to_uint stop{1} = W64.to_uint base{1} + 64 /\
       W64.to_uint base{1} <= W64.to_uint i{1} <= W64.to_uint stop{1}).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  auto => /> &1 &2 Hb Hs H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < W64.to_uint stop{2} by move: Hlt; rewrite ultE.
  have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
  rewrite (w64_add _ 64) 1,2:/# !rep_getd 1,2:/# /=.
  move=> r0 r1.
  by rewrite !rep_setd 1,2:/# w64_inc1 1:/#; smt().
auto => /> &2 Hb.
have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
by rewrite (w64_add _ 64) 1,2:/#; smt().
qed.

lemma stage64_equiv :
  equiv [R3Target.M.fwd__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 ~
         NTRUPlus768NTT.M.radix2_64__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 :
         rep rp{1} = rp{2} ==> rep res{1} = res{2}].
proof.
proc.
do ! (call block64_equiv; wp).
by auto => />; rewrite !uint_small.
qed.

lemma block32_equiv :
  equiv [R3Target.M.fwd__Radix2_32____radix2_32_block ~
         NTRUPlus768NTT.M.radix2_32____radix2_32_block :
         ={base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 64 <= 768 ==>
         rep res{1} = res{2}].
proof.
proc.
while (={i, stop, base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 64 <= 768 /\
       W64.to_uint stop{1} = W64.to_uint base{1} + 32 /\
       W64.to_uint base{1} <= W64.to_uint i{1} <= W64.to_uint stop{1}).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  auto => /> &1 &2 Hb Hs H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < W64.to_uint stop{2} by move: Hlt; rewrite ultE.
  have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
  rewrite (w64_add _ 32) 1,2:/# !rep_getd 1,2:/# /=.
  move=> r0 r1.
  by rewrite !rep_setd 1,2:/# w64_inc1 1:/#; smt().
auto => /> &2 Hb.
have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
by rewrite (w64_add _ 32) 1,2:/#; smt().
qed.

lemma stage32_equiv :
  equiv [R3Target.M.fwd__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 ~
         NTRUPlus768NTT.M.radix2_32__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 :
         rep rp{1} = rp{2} ==> rep res{1} = res{2}].
proof.
proc.
do ! (call block32_equiv; wp).
by auto => />; rewrite !uint_small.
qed.

lemma block16_equiv :
  equiv [R3Target.M.fwd__Radix2_16____radix2_16_block ~
         NTRUPlus768NTT.M.radix2_16____radix2_16_block :
         ={base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 32 <= 768 ==>
         rep res{1} = res{2}].
proof.
proc.
while (={i, stop, base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 32 <= 768 /\
       W64.to_uint stop{1} = W64.to_uint base{1} + 16 /\
       W64.to_uint base{1} <= W64.to_uint i{1} <= W64.to_uint stop{1}).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  auto => /> &1 &2 Hb Hs H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < W64.to_uint stop{2} by move: Hlt; rewrite ultE.
  have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
  rewrite (w64_add _ 16) 1,2:/# !rep_getd 1,2:/# /=.
  move=> r0 r1.
  by rewrite !rep_setd 1,2:/# w64_inc1 1:/#; smt().
auto => /> &2 Hb.
have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
by rewrite (w64_add _ 16) 1,2:/#; smt().
qed.

lemma stage16_equiv :
  equiv [R3Target.M.fwd__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 ~
         NTRUPlus768NTT.M.radix2_16__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 :
         rep rp{1} = rp{2} ==> rep res{1} = res{2}].
proof.
proc.
do ! (call block16_equiv; wp).
by auto => />; rewrite !uint_small.
qed.

lemma block8_equiv :
  equiv [R3Target.M.fwd__Radix2_8____radix2_8_block ~
         NTRUPlus768NTT.M.radix2_8____radix2_8_block :
         ={base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 16 <= 768 ==>
         rep res{1} = res{2}].
proof.
proc.
while (={i, stop, base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 16 <= 768 /\
       W64.to_uint stop{1} = W64.to_uint base{1} + 8 /\
       W64.to_uint base{1} <= W64.to_uint i{1} <= W64.to_uint stop{1}).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  auto => /> &1 &2 Hb Hs H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < W64.to_uint stop{2} by move: Hlt; rewrite ultE.
  have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
  rewrite (w64_add _ 8) 1,2:/# !rep_getd 1,2:/# /=.
  move=> r0 r1.
  by rewrite !rep_setd 1,2:/# w64_inc1 1:/#; smt().
auto => /> &2 Hb.
have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
by rewrite (w64_add _ 8) 1,2:/#; smt().
qed.

lemma stage8_equiv :
  equiv [R3Target.M.fwd__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 ~
         NTRUPlus768NTT.M.radix2_8__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 :
         rep rp{1} = rp{2} ==> rep res{1} = res{2}].
proof.
proc.
do ! (call block8_equiv; wp).
by auto => />; rewrite !uint_small.
qed.

lemma block4_equiv :
  equiv [R3Target.M.fwd__Radix2_4____radix2_4_block ~
         NTRUPlus768NTT.M.radix2_4____radix2_4_block :
         ={base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 8 <= 768 ==>
         rep res{1} = res{2}].
proof.
proc.
while (={i, stop, base, zeta_0} /\ rep rp{1} = rp{2} /\ W64.to_uint base{1} + 8 <= 768 /\
       W64.to_uint stop{1} = W64.to_uint base{1} + 4 /\
       W64.to_uint base{1} <= W64.to_uint i{1} <= W64.to_uint stop{1}).
+ wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  wp.
  call (_ : ={arg} ==> ={res}); first by sim.
  call (_ : ={arg} ==> ={res}); first by sim.
  auto => /> &1 &2 Hb Hs H0 H1 Hlt.
  have Hi : W64.to_uint i{2} < W64.to_uint stop{2} by move: Hlt; rewrite ultE.
  have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
  rewrite (w64_add _ 4) 1,2:/# !rep_getd 1,2:/# /=.
  move=> r0 r1.
  by rewrite !rep_setd 1,2:/# w64_inc1 1:/#; smt().
auto => /> &2 Hb.
have Hz : 0 <= W64.to_uint base{2} by smt(W64.to_uint_cmp).
by rewrite (w64_add _ 4) 1,2:/#; smt().
qed.

lemma stage4_equiv :
  equiv [R3Target.M.fwd__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 ~
         NTRUPlus768NTT.M.radix2_4__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 :
         rep rp{1} = rp{2} ==> rep res{1} = res{2}].
proof.
proc.
do ! (call block4_equiv; wp).
by auto => />; rewrite !uint_small.
qed.

lemma ntt_equiv :
  equiv [R3Target.M.r3_ntt ~ NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt :
         rep rp{1} = rp{2} /\ rep ap{1} = ap{2} ==> rep res{1} = res{2}].
proof.
proc; inline R3Target.M.fwd__jade_ntruplus_ntruplus768_amd64_ref_ntt.
wp.
call stage4_equiv; call stage8_equiv; call stage16_equiv; call stage32_equiv; call stage64_equiv.
call radix3_equiv; call stage1_equiv.
by auto.
qed.
