require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget Hpoly_extract Fq.
require import HAETAEStageView Radix2BufferContract.

import Ring.IntID IntOrder.

op observe (a : BArray1024.t) (i : int) : int =
  W32.to_sint (BArray1024.get32 a i).
op output_bound (x : int) : bool = -131072 <= x < 131072.
op input_bound (a : BArray1024.t) : bool =
  forall i, 0 <= i < 256 => -65536 <= observe a i < 65536.
op stage_root : int = 28837.

clone Radix2Buffer as Shared with
  type buffer <- BArray1024.t,
  op observe <- observe,
  op n <- 256,
  op q <- 64513,
  op bounded <- output_bound.

lemma first_root_certificate :
  (26964 * 50386) %% 64513 = stage_root /\
  stage_root = 426^128 %% 64513 /\
  (stage_root * stage_root + 1) %% 64513 = 0.
proof. by rewrite /stage_root /=. qed.

lemma first_twiddle :
  BArray1024.get32 HpolyTarget.jzetas 1 = W32.of_int 26964.
proof. by rewrite /HpolyTarget.jzetas BArray1024.get32_of_list32 1:// /=. qed.

lemma fqmul_extract_equiv :
  equiv [HpolyTarget.M.__fqmul ~ Hpoly_extract.M.__fqmul :
    ={a,b} ==> ={res}].
proof.
proc.
inline HpolyTarget.M.__montgomery_reduce Hpoly_extract.M.__montgomery_reduce.
sim.
qed.

lemma target_fqmul_exact (aa bb : int) :
  hoare [HpolyTarget.M.__fqmul :
    W32.to_sint a = aa /\ W32.to_sint b = bb ==>
    W32.to_sint res = Fq.SignedReductions.SREDC (aa * bb)].
proof. by conseq fqmul_extract_equiv (Fq.fqmul_corr_h aa bb) => /#. qed.

lemma first_multiply (x : int) :
  -65536 <= x < 65536 =>
  -64513 <= Fq.SignedReductions.SREDC (26964*x) < 64513 /\
  Fq.SignedReductions.SREDC (26964*x) %% 64513 = (x*stage_root) %% 64513.
proof.
move=> Hx.
have H := Fq.SignedReductions.SREDCp_corr (26964*x) _ _;
  first 2 by rewrite /Fq.q /Fq.SignedReductions.R /=; smt().
have [Hb Hm] := H.
rewrite /Fq.q in Hb.
rewrite /Fq.q in Hm.
split; first exact Hb.
rewrite Hm (_ : 26964*x*50386 = x*(26964*50386)) 1:/#.
by rewrite -modzMmr /= /stage_root.
qed.

lemma factor_actual_ntt :
  equiv [HpolyTarget.M._poly_ntt ~ HAETAEStageView.factored :
    ={rp} ==> ={res}].
proof.
proc.
inline {2} HAETAEStageView.prefix HAETAEStageView.suffix.
unroll {1} 5.
rcondt {1} 5; first by auto.
sim.
wp.
while (={zetasp, zetasctr, len, start} /\ rp{1} = rp0{2} /\
       zetasp{1} = HpolyTarget.jzetas).
+ wp.
  while (={zetasp, zetasctr, len, start, j, cmp, zeta_0} /\
         rp{1} = rp0{2} /\ zetasp{1} = HpolyTarget.jzetas).
  + inline HpolyTarget.M.__fqmul HpolyTarget.M.__montgomery_reduce.
    auto => /#.
  + auto => /#.
+ auto => /#.
qed.

lemma get_set32 (a : BArray1024.t) (i j : int) (w : W32.t) :
  0 <= i < 256 =>
  BArray1024.get32 (BArray1024.set32 a i w) j =
    if i = j then w else BArray1024.get32 a j.
proof.
move=> Hi.
change (BArray1024.get32d (BArray1024.set32d a (4*i) w) (4*j) =
  if i = j then w else BArray1024.get32d a (4*j)).
by rewrite BArray1024.get_set32E 1:/# 1:/#.
qed.

op update_pair (a : BArray1024.t) (j : int) (lo hi : W32.t) =
  BArray1024.set32 (BArray1024.set32 a (j+128) hi) j lo.

lemma update_low (a : BArray1024.t) (j : int) (lo hi : W32.t) :
  0 <= j < 128 => BArray1024.get32 (update_pair a j lo hi) j = lo.
proof. move=> Hj; by rewrite /update_pair get_set32 1:/# /=. qed.

lemma update_high (a : BArray1024.t) (j : int) (lo hi : W32.t) :
  0 <= j < 128 => BArray1024.get32 (update_pair a j lo hi) (j+128) = hi.
proof.
move=> Hj; rewrite /update_pair get_set32 1:/# ifF 1:/#.
by rewrite get_set32 1:/# /=.
qed.

lemma update_frame (a : BArray1024.t) (j : int) (lo hi : W32.t) :
  0 <= j < 128 => Shared.frame_except a (update_pair a j lo hi) j (j+128).
proof.
move=> Hj k Hk Hne0 Hne1.
rewrite /observe /update_pair get_set32 1:/# ifF 1:/#.
by rewrite get_set32 1:/# ifF 1:/#.
qed.

lemma butterfly_contract (lo hi t : W32.t) :
  -65536 <= W32.to_sint lo < 65536 =>
  -65536 <= W32.to_sint hi < 65536 =>
  W32.to_sint t = Fq.SignedReductions.SREDC (26964 * W32.to_sint hi) =>
  output_bound (W32.to_sint (lo+t)) /\
  output_bound (W32.to_sint (lo-t)) /\
  W32.to_sint (lo+t) %% 64513 =
    (W32.to_sint lo + W32.to_sint hi * stage_root) %% 64513 /\
  W32.to_sint (lo-t) %% 64513 =
    (W32.to_sint lo - W32.to_sint hi * stage_root) %% 64513.
proof.
move=> Hl Hh Ht.
have [Tb Tc] := first_multiply (W32.to_sint hi) Hh.
have Tbound : -64513 <= W32.to_sint t < 64513 by rewrite Ht.
have Tcongr : W32.to_sint t %% 64513 =
  (W32.to_sint hi * stage_root) %% 64513 by rewrite Ht.
have Eadd : W32.to_sint (lo+t) = W32.to_sint lo + W32.to_sint t.
+ apply W32.to_sintD_small; smt().
have Esub : W32.to_sint (lo-t) = W32.to_sint lo - W32.to_sint t.
+ apply W32.to_sintB_small; smt().
rewrite Eadd Esub /output_bound.
split; first smt().
split; first smt().
split.
+ by rewrite -modzDmr Tcongr modzDmr.
by rewrite -modzBm Tcongr modzBm.
qed.

lemma concrete_pair (a : BArray1024.t) (j : int) (t : W32.t) :
  0 <= j < 128 =>
  -65536 <= observe a j < 65536 =>
  -65536 <= observe a (j+128) < 65536 =>
  W32.to_sint t = Fq.SignedReductions.SREDC (26964 * observe a (j+128)) =>
  Shared.pair a
    (update_pair a j (BArray1024.get32 a j + t) (BArray1024.get32 a j - t))
    0 128 j stage_root.
proof.
move=> Hj Hl Hh Ht.
rewrite /Shared.pair /= (_ : 128+j = j+128) 1:/#.
rewrite /observe update_low 1:Hj update_high 1:Hj.
exact (butterfly_contract (BArray1024.get32 a j) (BArray1024.get32 a (j+128)) t
  Hl Hh Ht).
qed.

lemma concrete_progress_step (ap a : BArray1024.t) (j : int) (t : W32.t) :
  input_bound ap => 0 <= j < 128 =>
  Shared.pair_progress ap a 0 128 j stage_root =>
  W32.to_sint t = Fq.SignedReductions.SREDC (26964 * observe a (j+128)) =>
  Shared.pair_progress ap
    (update_pair a j (BArray1024.get32 a j + t) (BArray1024.get32 a j - t))
    0 128 (j+1) stage_root.
proof.
move=> Hinput Hj Hprogress Ht.
have [_ Hkeep] := Hprogress.
have E0 : observe a j = observe ap j by apply Hkeep; smt().
have E1 : observe a (j+128) = observe ap (j+128) by apply Hkeep; smt().
apply (Shared.pair_progress_step ap a
  (update_pair a j (BArray1024.get32 a j+t) (BArray1024.get32 a j-t))
  0 128 j stage_root); first 3 smt().
+ exact Hprogress.
+ apply concrete_pair; first exact Hj.
  - rewrite E0; apply Hinput; smt().
  - rewrite E1; apply Hinput; smt().
  exact Ht.
rewrite /= (_ : 128+j = j+128) 1:/#.
exact (update_frame a j (BArray1024.get32 a j+t) (BArray1024.get32 a j-t) Hj).
qed.

lemma prefix_functional (ap : BArray1024.t) :
  input_bound ap =>
  hoare [HAETAEStageView.prefix : rp = ap ==>
    Shared.prefix ap res.`1 0 128 128 stage_root /\ res.`2 = 1 /\ res.`3 = 64].
proof.
move=> Hinput.
proc.
seq 5 : (rp = ap /\ zetasp = HpolyTarget.jzetas /\ zetasctr = 0 /\
         len = 128 /\ start = 0).
+ auto => />.
unroll 1.
rcondt 1; first by auto => /#.
seq 5 : (rp = ap /\ zetasctr = 1 /\ len = 128 /\ start = 0 /\
         j = 0 /\ cmp = 128 /\ zeta_0 = W32.of_int 26964).
+ wp; skip => />.
  exact first_twiddle.
seq 1 : (j = 128 /\ len = 128 /\ zetasctr = 1 /\
         Shared.pair_progress ap rp 0 128 128 stage_root).
+ while (0 <= j <= 128 /\ len = 128 /\ zetasctr = 1 /\ cmp = 128 /\
         zeta_0 = W32.of_int 26964 /\
         Shared.pair_progress ap rp 0 128 j stage_root); last first.
  - skip => />.
    split.
    + exact (Shared.prefix_zero ap ap 0 128 stage_root).
    smt().
  wp.
  ecall (target_fqmul_exact 26964 (W32.to_sint coeff)).
  wp; skip => /> &hr Hj0 Hj1 Hprefix Hkeep Hloop.
  have Hprogress : Shared.pair_progress ap rp{hr} 0 128 j{hr} stage_root
    by split; assumption.
  split.
  - rewrite W32.of_sintK /W32.smod /=; done.
  move=> _ t0 Ht.
  have Hj : 0 <= j{hr} < 128 by smt().
  split; first smt().
  apply (concrete_progress_step ap rp{hr} j{hr} t0 Hinput Hj Hprogress).
  exact Ht.
rcondf 3; first by auto => /#.
auto => />; rewrite /Shared.pair_progress; smt().
qed.

lemma target_fqmul_lossless : islossless HpolyTarget.M.__fqmul.
proof. proc; islossless. qed.

lemma prefix_lossless : islossless HAETAEStageView.prefix.
proof.
proc.
wp.
while (len = 128 /\ (start = 0 \/ start = 256)) (256-start); last first.
+ auto => />; smt().
move=> remaining.
wp.
while (len = 128 /\ start = 0 /\ cmp = 128 /\ 0 <= j <= 128) (128-j);
  last first.
+ auto => />; smt().
move=> inner_remaining.
wp.
call target_fqmul_lossless.
auto => />; smt().
qed.

lemma prefix_total (ap : BArray1024.t) :
  input_bound ap =>
  phoare [HAETAEStageView.prefix : rp = ap ==>
    Shared.prefix ap res.`1 0 128 128 stage_root /\ res.`2 = 1 /\ res.`3 = 64] = 1%r.
proof.
move=> Hinput.
by conseq prefix_lossless (prefix_functional ap Hinput).
qed.
