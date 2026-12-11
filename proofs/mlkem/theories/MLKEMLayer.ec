require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray256 BArray512 MLKEMRefTarget MLKEMArithmetic MLKEMLayerView Radix2BufferContract.
import Ring.IntID IntOrder.

op observe (a:BArray512.t) (i:int) = W16.to_sint (BArray512.get16 a i).
op decode = MLKEMArithmetic.decode.
op twiddle (i : int) : W16.t = BArray256.get16 MLKEMRefTarget.jzetas i.
op roots (counter : int) : int -> int = fun b => decode (twiddle (counter+b+1)).
op twiddles_valid (counter count : int) : bool =
  forall b, 0 <= b < count => -3329 <= W16.to_sint (twiddle (counter+b+1)) < 3329.


lemma get_set16 (a:BArray512.t) (i j:int) (w:W16.t) :
  0<=i<256 => BArray512.get16 (BArray512.set16 a i w) j =
    if i=j then w else BArray512.get16 a j.
proof.
move=> Hi.
change (BArray512.get16d (BArray512.set16d a (2*i) w) (2*j) =
  if i=j then w else BArray512.get16d a (2*j)).
by rewrite BArray512.get_set16E 1:/# 1:/#.
qed.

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
  0 < input_limit <= 28672 /\ input_limit + 3329 <= output_limit /\
  output_limit <= 32768.
op bounded (x : int) : bool = -output_limit <= x < output_limit.
op input_bound (a : BArray512.t) : bool =
  forall i, 0 <= i < 256 => -input_limit <= observe a i < input_limit.
op block_input (a : BArray512.t) (base width : int) : bool =
  forall j, base <= j < base+2*width => -input_limit <= observe a j < input_limit.

clone Radix2Buffer as Shared with
  type buffer <- BArray512.t,
  op observe <- observe,
  op n <- 256,
  op q <- 3329,
  op bounded <- bounded.

lemma multiply_bound (z : W16.t) (x : int) :
  admissible => -3329 <= W16.to_sint z < 3329 =>
  -input_limit <= x < input_limit =>
  -3329 <= MLKEMArithmetic.SignedReductions.SREDC (W16.to_sint z*x) < 3329 /\
  MLKEMArithmetic.SignedReductions.SREDC (W16.to_sint z*x) %% 3329 = (x*decode z) %% 3329.
proof.
move=> Ha Hz Hx.
apply MLKEMArithmetic.multiply_correct; first exact Hz.
by move: Ha; rewrite /admissible; smt().
qed.

lemma butterfly_contract (z lo hi t : W16.t) :
  admissible => -3329 <= W16.to_sint z < 3329 =>
  -input_limit <= W16.to_sint lo < input_limit =>
  -input_limit <= W16.to_sint hi < input_limit =>
  W16.to_sint t = MLKEMArithmetic.SignedReductions.SREDC (W16.to_sint z * W16.to_sint hi) =>
  bounded (W16.to_sint (lo+t)) /\ bounded (W16.to_sint (lo-t)) /\
  W16.to_sint (lo+t) %% 3329 =
    (W16.to_sint lo + W16.to_sint hi * decode z) %% 3329 /\
  W16.to_sint (lo-t) %% 3329 =
    (W16.to_sint lo - W16.to_sint hi * decode z) %% 3329.
proof.
move=> Ha Hz Hl Hh Ht.
have [Hb Hc] := multiply_bound z (W16.to_sint hi) Ha Hz Hh.
have Tb : -3329 <= W16.to_sint t < 3329 by rewrite Ht.
have Tc : W16.to_sint t %% 3329 = (W16.to_sint hi*decode z) %% 3329 by rewrite Ht.
have E0 : W16.to_sint (lo+t) = W16.to_sint lo + W16.to_sint t.
+ apply W16.to_sintD_small; move: Ha; rewrite /admissible; smt().
have E1 : W16.to_sint (lo-t) = W16.to_sint lo - W16.to_sint t.
+ apply W16.to_sintB_small; move: Ha; rewrite /admissible; smt().
rewrite E0 E1 /bounded.
split; first by move: Ha; rewrite /admissible; smt().
split; first by move: Ha; rewrite /admissible; smt().
split.
+ by rewrite -modzDmr Tc modzDmr.
by rewrite -modzBm Tc modzBm.
qed.

op update_pair (a : BArray512.t) (j width : int) (lo hi : W16.t) =
  BArray512.set16 (BArray512.set16 a (j+width) hi) j lo.

lemma update_frame (a : BArray512.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 256 => 0 <= j+width < 256 =>
  Shared.frame_except a (update_pair a j width lo hi) j (j+width).
proof.
move=> Hj Hw k Hk Hne0 Hne1.
rewrite /observe  /update_pair
 get_set16 1:Hj ifF 1:/#.
by rewrite get_set16 1:Hw ifF 1:/#.
qed.

lemma update_low (a : BArray512.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 256 => 0 < width =>
  BArray512.get16 (update_pair a j width lo hi) j = lo.
proof. move=> Hj Hw; by rewrite /update_pair get_set16 1:Hj /=. qed.

lemma update_high (a : BArray512.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 256 => 0 <= j+width < 256 => 0 < width =>
  BArray512.get16 (update_pair a j width lo hi) (j+width) = hi.
proof.
move=> Hj Hjw Hw; rewrite /update_pair get_set16 1:Hj ifF 1:/#.
by rewrite get_set16 1:Hjw /=.
qed.

lemma concrete_progress_step (ap a : BArray512.t) (base width k : int)
    (z t : W16.t) :
  admissible => 0 <= base => 0 <= k < width => base+2*width <= 256 =>
  block_input ap base width => -3329 <= W16.to_sint z < 3329 =>
  Shared.pair_progress ap a base width k (decode z) =>
  W16.to_sint t = MLKEMArithmetic.SignedReductions.SREDC
    (W16.to_sint z * observe a (base+width+k)) =>
  Shared.pair_progress ap
    (update_pair a (base+k) width
      (BArray512.get16 a (base+k)+t) (BArray512.get16 a (base+k)-t))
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
  (update_pair a (base+k) width (BArray512.get16 a (base+k)+t)
    (BArray512.get16 a (base+k)-t)) base width k (decode z)); first 3 assumption.
+ exact Hprogress.
+ rewrite /Shared.pair /= /observe .
  have E : base+width+k = base+k+width by ring.
  rewrite E update_low 1:/# 1:/# update_high 1:/# 1:/# 1:/#.
  rewrite -E.
  exact (butterfly_contract z (BArray512.get16 a (base+k))
    (BArray512.get16 a (base+width+k)) t Ha Hz Hl Hh Ht).
have E : base+k+width = base+width+k by ring.
rewrite -E.
apply update_frame; smt().
qed.

lemma block_functional (ap : BArray512.t) (base width : int) (z : W16.t) :
  admissible => 0 <= base => 0 < width => base+2*width <= 256 =>
  block_input ap base width => -3329 <= W16.to_sint z < 3329 =>
  hoare [MLKEMLayerView.block : rp=ap /\ start=base /\ len=width /\ zeta_0=z ==>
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
ecall (MLKEMArithmetic.target_fqmul_exact (W16.to_sint t) (W16.to_sint z)).
wp; skip => /> &hr Hj0 Hj1 Hprefix Hkeep Hloop.
move=> t0 Ht.
have Hprogress : Shared.pair_progress ap rp{hr} base width (j{hr}-base) (decode z)
  by split; assumption.
have Hk : 0 <= j{hr}-base < width by smt().
have H := concrete_progress_step ap rp{hr} base width (j{hr}-base) z t0
  Ha Hb Hk Hn Hinput Hz Hprogress _.
+ move: Ht; rewrite /observe ; smt().
split; first smt().
move: H; rewrite /update_pair; smt().
qed.

lemma block_control_total (base width : int) :
  0 <= width =>
  phoare [MLKEMLayerView.block : start=base /\ len=width ==>
    res.`2=base+width] = 1%r.
proof.
move=> Hw.
proc.
while (start=base /\ len=width /\ cmp=base+width /\ base<=j<=base+width)
      (base+width-j); last first.
+ auto => />; smt().
move=> remaining.
wp.
call MLKEMArithmetic.target_fqmul_lossless.
auto => />; smt().
qed.

lemma block_total (ap : BArray512.t) (base width : int) (z : W16.t) :
  admissible => 0 <= base => 0 < width => base+2*width <= 256 =>
  block_input ap base width => -3329 <= W16.to_sint z < 3329 =>
  phoare [MLKEMLayerView.block : rp=ap /\ start=base /\ len=width /\ zeta_0=z ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width] = 1%r.
proof.
move=> Ha Hb Hw Hn Hi Hz.
have Hll := block_control_total base width _; first smt().
have Hfun := block_functional ap base width z Ha Hb Hw Hn Hi Hz.
by conseq Hll Hfun.
qed.

op output_before (rp : BArray512.t) (stop : int) : bool =
  forall j, 0 <= j < stop => bounded (observe rp j).
op output_bound (rp : BArray512.t) : bool = output_before rp 256.

lemma prefix_full_bounds (ap rp : BArray512.t) (base width root j : int) :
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

lemma input_from_progress (ap rp : BArray512.t) (width count i counter : int) :
  0 < width => 2*width*count=256 => 0 <= i < count => input_bound ap =>
  Shared.stage_progress ap rp width i (roots counter) =>
  block_input rp (2*width*i) width.
proof.
move=> Hw Hn Hi Hinput [_ Hsuffix] j Hj.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
have E := Hsuffix j _; first smt().
rewrite E; apply Hinput; smt().
qed.

lemma layer_progress_step (ap before after : BArray512.t)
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

lemma block_call (ap : BArray512.t) (base width : int) (z : W16.t) :
  hoare [MLKEMLayerView.block :
    rp=ap /\ start=base /\ len=width /\ zeta_0=z /\
    admissible /\ 0<=base /\ 0<width /\ base+2*width<=256 /\
    block_input ap base width /\ -3329<=W16.to_sint z<3329 ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width].
proof.
case (admissible /\ 0<=base /\ 0<width /\ base+2*width<=256 /\
      block_input ap base width /\ -3329<=W16.to_sint z<3329) => H;
  last by exfalso => /#.
have [Ha [Hb [Hw [Hn [Hi Hz]]]]] := H.
by conseq (block_functional ap base width z Ha Hb Hw Hn Hi Hz) => /#.
qed.

lemma layer_functional (ap : BArray512.t) (width count counter : int) :
  admissible => 0 < width => 2*width*count=256 =>
  0 <= counter => counter+count < 128 =>
  twiddles_valid counter count => input_bound ap =>
  hoare [MLKEMLayerView.layer : rp=ap /\ len=width /\ zetasctr=counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=counter+count /\ res.`3=width %/ 2].
proof.
move=> Ha Hw Hn Hcounter Htable Hzetas Hinput.
proc.
seq 2 : (rp=ap /\ len=width /\ zetasctr=counter /\ start=0 /\
         zetasp=MLKEMRefTarget.jzetas).
+ auto => />.
wp.
while (len=width /\ zetasp=MLKEMRefTarget.jzetas /\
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
  by move: Hz; rewrite !W16.of_intE /=.
move=> _ _ _ _ _ _ _ _ _ _ result Hcur Hframe Hj.
have Er : decode (BArray256.get16 MLKEMRefTarget.jzetas (zetasctr{hr}+1)) =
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
  phoare [MLKEMLayerView.layer : len=width /\ zetasctr=counter ==>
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

lemma layer_total (ap : BArray512.t) (width count counter : int) :
  admissible => 0 < width => 2*width*count=256 =>
  0 <= counter => counter+count < 128 =>
  twiddles_valid counter count => input_bound ap =>
  phoare [MLKEMLayerView.layer : rp=ap /\ len=width /\ zetasctr=counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=counter+count /\ res.`3=width %/ 2] = 1%r.
proof.
move=> Ha Hw Hn Hcounter Htable Hz Hi.
have Hll := layer_control_total width count counter Hw Hn.
have Hfun := layer_functional ap width count counter Ha Hw Hn Hcounter Htable Hz Hi.
by conseq Hll Hfun.
qed.

end LayerBounds.
