require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyTarget Fq HAETAELayerView Radix2BufferContract.
require HAETAEStage128.
import Ring.IntID IntOrder.

op observe = HAETAEStage128.observe.
op decode (z : W32.t) : int = (W32.to_sint z * 50386) %% 64513.
op twiddle (i : int) : W32.t = BArray1024.get32 HpolyTarget.jzetas i.
op roots (counter : int) : int -> int = fun b => decode (twiddle (counter+b+1)).
op twiddles_valid (counter count : int) : bool =
  forall b, 0 <= b < count => -64513 <= W32.to_sint (twiddle (counter+b+1)) < 64513.

lemma geometry (width count i : int) :
  0 < width => 2*width*count = 256 => 0 <= i < count =>
  0 <= 2*width*i /\ 2*width*i + 2*width <= 256.
proof.
move=> Hw Hn Hi; split.
+ apply IntOrder.mulr_ge0; smt().
have H : 2*width*(i+1) <= 2*width*count.
+ apply IntOrder.ler_wpmul2l; smt().
have E : 2*width*(i+1) = 2*width*i+2*width by ring.
smt().
qed.

lemma complete_count (width count i : int) :
  0 < width => 2*width*count = 256 => 0 <= i <= count =>
  256 <= 2*width*i => i = count.
proof.
move=> Hw Hn Hi Hstop.
case (i = count) => // Hne.
have [_ H] := geometry width count i Hw Hn _; first smt().
smt().
qed.

abstract theory LayerBounds.
op input_limit : int.
op output_limit : int.
op admissible : bool =
  0 < input_limit <= 16777216 /\ input_limit + 64513 <= output_limit /\
  output_limit <= 2147483648.
op bounded (x : int) : bool = -output_limit <= x < output_limit.
op input_bound (a : BArray1024.t) : bool =
  forall i, 0 <= i < 256 => -input_limit <= observe a i < input_limit.
op block_input (a : BArray1024.t) (base width : int) : bool =
  forall j, base <= j < base+2*width => -input_limit <= observe a j < input_limit.

clone Radix2Buffer as Shared with
  type buffer <- BArray1024.t,
  op observe <- observe,
  op n <- 256,
  op q <- 64513,
  op bounded <- bounded.

lemma multiply_bound (z : W32.t) (x : int) :
  admissible => -64513 <= W32.to_sint z < 64513 =>
  -input_limit <= x < input_limit =>
  -64513 <= Fq.SignedReductions.SREDC (W32.to_sint z*x) < 64513 /\
  Fq.SignedReductions.SREDC (W32.to_sint z*x) %% 64513 = (x*decode z) %% 64513.
proof.
rewrite /admissible; move=> Ha Hz Hx.
have Hx24 : -16777216 <= x <= 16777216 by smt().
have Hzabs : `|W32.to_sint z| <= 64513 by rewrite ler_norml; smt().
have Hxabs : `|x| <= 16777216 by rewrite ler_norml; smt().
have Hprod : `|W32.to_sint z*x| <= 64513*16777216.
+ rewrite normrM; apply ler_pmul; smt(normr_ge0).
have Hp : -1082348535808 <= W32.to_sint z*x <= 1082348535808
  by move: Hprod; rewrite ler_norml; smt().
have H := Fq.SignedReductions.SREDCp_corr (W32.to_sint z*x) _ _;
 first 2 by rewrite /Fq.q /Fq.SignedReductions.R /=; smt().
have [Hb Hm] := H.
rewrite /Fq.q in Hb.
rewrite /Fq.q in Hm.
split; first exact Hb.
rewrite Hm (_ : W32.to_sint z*x*50386 = x*(W32.to_sint z*50386)) 1:/#.
by rewrite /decode -modzMmr.
qed.

lemma butterfly_contract (z lo hi t : W32.t) :
  admissible => -64513 <= W32.to_sint z < 64513 =>
  -input_limit <= W32.to_sint lo < input_limit =>
  -input_limit <= W32.to_sint hi < input_limit =>
  W32.to_sint t = Fq.SignedReductions.SREDC (W32.to_sint z * W32.to_sint hi) =>
  bounded (W32.to_sint (lo+t)) /\ bounded (W32.to_sint (lo-t)) /\
  W32.to_sint (lo+t) %% 64513 =
    (W32.to_sint lo + W32.to_sint hi * decode z) %% 64513 /\
  W32.to_sint (lo-t) %% 64513 =
    (W32.to_sint lo - W32.to_sint hi * decode z) %% 64513.
proof.
move=> Ha Hz Hl Hh Ht.
have [Hb Hc] := multiply_bound z (W32.to_sint hi) Ha Hz Hh.
have Tb : -64513 <= W32.to_sint t < 64513 by rewrite Ht.
have Tc : W32.to_sint t %% 64513 = (W32.to_sint hi*decode z) %% 64513 by rewrite Ht.
have E0 : W32.to_sint (lo+t) = W32.to_sint lo + W32.to_sint t.
+ apply W32.to_sintD_small; move: Ha; rewrite /admissible; smt().
have E1 : W32.to_sint (lo-t) = W32.to_sint lo - W32.to_sint t.
+ apply W32.to_sintB_small; move: Ha; rewrite /admissible; smt().
rewrite E0 E1 /bounded.
split; first by move: Ha; rewrite /admissible; smt().
split; first by move: Ha; rewrite /admissible; smt().
split.
+ by rewrite -modzDmr Tc modzDmr.
by rewrite -modzBm Tc modzBm.
qed.

op update_pair (a : BArray1024.t) (j width : int) (lo hi : W32.t) =
  BArray1024.set32 (BArray1024.set32 a (j+width) hi) j lo.

lemma update_frame (a : BArray1024.t) (j width : int) (lo hi : W32.t) :
  0 <= j < 256 => 0 <= j+width < 256 =>
  Shared.frame_except a (update_pair a j width lo hi) j (j+width).
proof.
move=> Hj Hw k Hk Hne0 Hne1.
rewrite /observe /HAETAEStage128.observe /update_pair
 HAETAEStage128.get_set32 1:Hj ifF 1:/#.
by rewrite HAETAEStage128.get_set32 1:Hw ifF 1:/#.
qed.

lemma update_low (a : BArray1024.t) (j width : int) (lo hi : W32.t) :
  0 <= j < 256 => 0 < width =>
  BArray1024.get32 (update_pair a j width lo hi) j = lo.
proof. move=> Hj Hw; by rewrite /update_pair HAETAEStage128.get_set32 1:Hj /=. qed.

lemma update_high (a : BArray1024.t) (j width : int) (lo hi : W32.t) :
  0 <= j < 256 => 0 <= j+width < 256 => 0 < width =>
  BArray1024.get32 (update_pair a j width lo hi) (j+width) = hi.
proof.
move=> Hj Hjw Hw; rewrite /update_pair HAETAEStage128.get_set32 1:Hj ifF 1:/#.
by rewrite HAETAEStage128.get_set32 1:Hjw /=.
qed.

lemma concrete_progress_step (ap a : BArray1024.t) (base width k : int)
    (z t : W32.t) :
  admissible => 0 <= base => 0 <= k < width => base+2*width <= 256 =>
  block_input ap base width => -64513 <= W32.to_sint z < 64513 =>
  Shared.pair_progress ap a base width k (decode z) =>
  W32.to_sint t = Fq.SignedReductions.SREDC
    (W32.to_sint z * observe a (base+width+k)) =>
  Shared.pair_progress ap
    (update_pair a (base+k) width
      (BArray1024.get32 a (base+k)+t) (BArray1024.get32 a (base+k)-t))
    base width (k+1) (decode z).
proof.
move=> Ha Hbase Hk Hn Hinput Hz Hprogress Ht.
have [_ Hkeep] := Hprogress.
have E0 := Hkeep (base+k) _ _ _; first 3 smt().
have E1 := Hkeep (base+width+k) _ _ _; first 3 smt().
have Hl : -input_limit <= observe a (base+k) < input_limit.
+ rewrite E0; apply Hinput; smt().
have Hh : -input_limit <= observe a (base+width+k) < input_limit.
+ rewrite E1; apply Hinput; smt().
apply (Shared.pair_progress_step ap a
  (update_pair a (base+k) width (BArray1024.get32 a (base+k)+t)
    (BArray1024.get32 a (base+k)-t)) base width k (decode z)); first 3 assumption.
+ exact Hprogress.
+ rewrite /Shared.pair /= /observe /HAETAEStage128.observe.
  have E : base+width+k = base+k+width by ring.
  rewrite E update_low 1:/# 1:/# update_high 1:/# 1:/# 1:/#.
  rewrite -E.
  exact (butterfly_contract z (BArray1024.get32 a (base+k))
    (BArray1024.get32 a (base+width+k)) t Ha Hz Hl Hh Ht).
have E : base+k+width = base+width+k by ring.
rewrite -E.
apply update_frame; smt().
qed.

lemma block_functional (ap : BArray1024.t) (base width : int) (z : W32.t) :
  admissible => 0 <= base => 0 < width => base+2*width <= 256 =>
  block_input ap base width => -64513 <= W32.to_sint z < 64513 =>
  hoare [HAETAELayerView.block : rp=ap /\ start=base /\ len=width /\ zeta_0=z ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width].
proof.
move=> Ha Hb Hw Hn Hinput Hz.
proc.
seq 3 : (rp=ap /\ start=base /\ len=width /\ zeta_0=z /\ j=base /\ cmp=base+width).
+ auto => />.
while (base <= j <= base+width /\ start=base /\ len=width /\ zeta_0=z /\
       cmp=base+width /\ Shared.pair_progress ap rp base width (j-base) (decode z));
  last first.
+ skip => />.
  split.
  - smt(Shared.pair_progress_zero).
  move=> j0 rp0 Hexit Hlo Hhi Hprefix Hkeep.
  have Ej : j0=base+width by smt().
  split.
  - move: Hprefix; rewrite Ej; smt().
  split; last exact Ej.
  move=> i Hi Hfar; apply Hkeep; smt().
wp.
ecall (HAETAEStage128.target_fqmul_exact (W32.to_sint z) (W32.to_sint coeff)).
wp; skip => /> &hr Hj0 Hj1 Hprefix Hkeep Hloop.
move=> t0 Ht.
have Hprogress : Shared.pair_progress ap rp{hr} base width (j{hr}-base) (decode z)
  by split; assumption.
have Hk : 0 <= j{hr}-base < width by smt().
have H := concrete_progress_step ap rp{hr} base width (j{hr}-base) z t0
  Ha Hb Hk Hn Hinput Hz Hprogress _.
+ move: Ht; rewrite /observe /HAETAEStage128.observe; smt().
split; first smt().
move: H; rewrite /update_pair; smt().
qed.

lemma block_control_total (base width : int) :
  0 <= width =>
  phoare [HAETAELayerView.block : start=base /\ len=width ==>
    res.`2=base+width] = 1%r.
proof.
move=> Hw.
proc.
while (start=base /\ len=width /\ cmp=base+width /\ base<=j<=base+width)
      (base+width-j); last first.
+ auto => />; smt().
move=> remaining.
wp.
call HAETAEStage128.target_fqmul_lossless.
auto => />; smt().
qed.

lemma block_total (ap : BArray1024.t) (base width : int) (z : W32.t) :
  admissible => 0 <= base => 0 < width => base+2*width <= 256 =>
  block_input ap base width => -64513 <= W32.to_sint z < 64513 =>
  phoare [HAETAELayerView.block : rp=ap /\ start=base /\ len=width /\ zeta_0=z ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width] = 1%r.
proof.
move=> Ha Hb Hw Hn Hi Hz.
have Hll := block_control_total base width _; first smt().
have Hfun := block_functional ap base width z Ha Hb Hw Hn Hi Hz.
by conseq Hll Hfun.
qed.

op output_before (rp : BArray1024.t) (stop : int) : bool =
  forall j, 0 <= j < stop => bounded (observe rp j).
op output_bound (rp : BArray1024.t) : bool = output_before rp 256.

lemma prefix_full_bounds (ap rp : BArray1024.t) (base width root j : int) :
  0 < width => base <= j < base+2*width =>
  Shared.prefix ap rp base width width root => bounded (observe rp j).
proof.
move=> Hw Hj Hp.
case (j < base+width) => Hhalf.
+ have H := Hp (j-base) _; first smt().
  rewrite /Shared.pair in H; smt().
have H := Hp (j-base-width) _; first smt().
rewrite /Shared.pair in H; smt().
qed.

lemma input_from_progress (ap rp : BArray1024.t) (width count i counter : int) :
  0 < width => 2*width*count=256 => 0 <= i < count => input_bound ap =>
  Shared.stage_progress ap rp width i (roots counter) =>
  block_input rp (2*width*i) width.
proof.
move=> Hw Hn Hi Hinput [_ Hsuffix] j Hj.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
have E := Hsuffix j _; first smt().
rewrite E; apply Hinput; smt().
qed.

lemma layer_progress_step (ap before after : BArray1024.t)
    (width count i counter : int) :
  0 < width => 2*width*count=256 => 0 <= i < count =>
  Shared.stage_progress ap before width i (roots counter) =>
  output_before before (2*width*i) =>
  Shared.prefix before after (2*width*i) width width (roots counter i) =>
  Shared.block_frame before after (2*width*i) width =>
  Shared.stage_progress ap after width (i+1) (roots counter) /\
  output_before after (2*width*(i+1)).
proof.
move=> Hw Hn Hi Hp Hb Hcur Hframe.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
split.
+ apply (Shared.progress_step ap before after width i (roots counter)); smt().
move=> j Hj.
case (j < 2*width*i) => Hpast.
+ have E := Hframe j _ _; first 2 smt().
  rewrite E; apply Hb; smt().
have Hjcur : 2*width*i <= j < 2*width*i+2*width by smt().
exact (prefix_full_bounds before after (2*width*i) width (roots counter i) j Hw Hjcur Hcur).
qed.

lemma block_call (ap : BArray1024.t) (base width : int) (z : W32.t) :
  hoare [HAETAELayerView.block :
    rp=ap /\ start=base /\ len=width /\ zeta_0=z /\
    admissible /\ 0<=base /\ 0<width /\ base+2*width<=256 /\
    block_input ap base width /\ -64513<=W32.to_sint z<64513 ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width].
proof.
case (admissible /\ 0<=base /\ 0<width /\ base+2*width<=256 /\
      block_input ap base width /\ -64513<=W32.to_sint z<64513) => H;
  last by exfalso => /#.
have [Ha [Hb [Hw [Hn [Hi Hz]]]]] := H.
by conseq (block_functional ap base width z Ha Hb Hw Hn Hi Hz) => /#.
qed.

lemma layer_functional (ap : BArray1024.t) (width count counter : int) :
  admissible => 0 < width => 2*width*count=256 =>
  0 <= counter => counter+count < 256 =>
  twiddles_valid counter count => input_bound ap =>
  hoare [HAETAELayerView.layer : rp=ap /\ len=width /\ zetasctr=counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=counter+count /\ res.`3=width %/ 2].
proof.
move=> Ha Hw Hn Hcounter Htable Hzetas Hinput.
proc.
seq 2 : (rp=ap /\ len=width /\ zetasctr=counter /\ start=0 /\
         zetasp=HpolyTarget.jzetas).
+ auto => />.
wp.
while (len=width /\ zetasp=HpolyTarget.jzetas /\
       0 <= zetasctr-counter <= count /\ start=2*width*(zetasctr-counter) /\
       Shared.stage_progress ap rp width (zetasctr-counter) (roots counter) /\
       output_before rp start); last first.
+ skip => />.
  split.
  - have H0 := Shared.progress_zero ap width (roots counter).
    rewrite /output_before; smt().
  move=> rp0 ctr0 Hexit Hi0 Hi1 Hdone Hsuffix Hbounds.
  have E : ctr0-counter=count by apply (complete_count width count (ctr0-counter)); smt().
  split.
  - rewrite /Shared.stage; smt().
  split.
  - move: Hbounds; rewrite E Hn /output_bound; done.
  smt().
wp.
ecall (block_call rp start width zeta_0).
wp; skip => /> &hr Hlo Hhi Hdone Hsuffix Hbounds Hloop.
have Hi : 0 <= zetasctr{hr}-counter < count by smt().
have [Hb He] := geometry width count (zetasctr{hr}-counter) Hw Hn Hi.
have Hp : Shared.stage_progress ap rp{hr} width (zetasctr{hr}-counter) (roots counter)
  by split; assumption.
have Hbi := input_from_progress ap rp{hr} width count (zetasctr{hr}-counter)
  counter Hw Hn Hi Hinput Hp.
have Hz := Hzetas (zetasctr{hr}-counter) Hi.
have Ez : counter+(zetasctr{hr}-counter)+1 = zetasctr{hr}+1 by ring.
move: Hz; rewrite Ez /twiddle => Hz.
split.
+ split; first exact Hb.
  split; first exact He.
  split; first exact Hbi.
  by move: Hz; rewrite !W32.of_intE /=.
move=> _ _ _ _ _ _ _ _ _ _ result Hcur Hframe Hj.
have Er : decode (BArray1024.get32 HpolyTarget.jzetas (zetasctr{hr}+1)) =
  roots counter (zetasctr{hr}-counter) by rewrite /roots /twiddle Ez.
have Hnext := layer_progress_step ap rp{hr} result.`1 width count
  (zetasctr{hr}-counter) counter Hw Hn Hi Hp Hbounds _ Hframe.
+ move: Hcur; rewrite Er; done.
have Ei : zetasctr{hr}+1-counter = (zetasctr{hr}-counter)+1 by ring.
rewrite Ei; split; first smt().
split; first smt().
have Eend : result.`2+width=2*width*((zetasctr{hr}-counter)+1).
+ rewrite Hj; ring.
rewrite Eend.
have [[Hdp Hsp] Hbp] := Hnext.
split.
+ split.
  - move=> b Hb0 Hb1; apply Hdp; by split.
  move=> j Hj0 Hj1; apply Hsp; by split.
exact Hbp.
qed.

lemma layer_control_total (width count counter : int) :
  0 < width => 2*width*count=256 =>
  phoare [HAETAELayerView.layer : len=width /\ zetasctr=counter ==>
    res.`2=counter+count /\ res.`3=width %/ 2] = 1%r.
proof.
move=> Hw Hn.
have Hw0 : 0 <= width by smt().
proc.
wp.
while (len=width /\ 0 <= zetasctr-counter <= count /\
       start=2*width*(zetasctr-counter)) (count-(zetasctr-counter)); last first.
+ auto => />.
  split; first smt().
  move=> ctr0; split; first smt().
  move=> Hexit Hi0 Hi1.
  have E := complete_count width count (ctr0-counter) Hw Hn _ _; first 2 smt().
  smt().
move=> remaining.
wp.
ecall (block_control_total start width Hw0).
auto => />; smt().
qed.

lemma layer_total (ap : BArray1024.t) (width count counter : int) :
  admissible => 0 < width => 2*width*count=256 =>
  0 <= counter => counter+count < 256 =>
  twiddles_valid counter count => input_bound ap =>
  phoare [HAETAELayerView.layer : rp=ap /\ len=width /\ zetasctr=counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=counter+count /\ res.`3=width %/ 2] = 1%r.
proof.
move=> Ha Hw Hn Hcounter Htable Hz Hi.
have Hll := layer_control_total width count counter Hw Hn.
have Hfun := layer_functional ap width count counter Ha Hw Hn Hcounter Htable Hz Hi.
by conseq Hll Hfun.
qed.

end LayerBounds.
