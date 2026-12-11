require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAArithmetic MLDSALayerView Radix2BufferContract.
require MLDSALayerSource.
import Ring.IntID IntOrder.

op observe (a:BArray1024.t) (i:int) = W32.to_sint (BArray1024.get32 a i).
op decode = MLDSAArithmetic.decode.
op twiddle (i:int) = BArray1024.get32 MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R i.
op roots (counter:int) : int -> int = fun b => decode (twiddle (counter+b+1)).
op twiddles_valid (counter count:int) =
  forall b, 0<=b<count => -8380417<=W32.to_sint (twiddle(counter+b+1))<8380417.

lemma get_set32 (a:BArray1024.t) (i j:int) (w:W32.t) :
  0<=i<256 => BArray1024.get32 (BArray1024.set32 a i w) j =
    if i=j then w else BArray1024.get32 a j.
proof.
move=> Hi.
change (BArray1024.get32d (BArray1024.set32d a (4*i) w) (4*j) =
  if i=j then w else BArray1024.get32d a (4*j)).
by rewrite BArray1024.get_set32E 1:/# 1:/#.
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
  0 < input_limit <= 134217728 /\ input_limit + 8380417 <= output_limit /\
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
  op q <- 8380417,
  op bounded <- bounded.

lemma multiply_bound (z:W32.t) (x:int) :
  admissible => -8380417 <= W32.to_sint z < 8380417 =>
  -input_limit <= x < input_limit =>
  -8380417 <= MLDSAArithmetic.SignedReductions.SREDC (W32.to_sint z*x) < 8380417 /\
  MLDSAArithmetic.SignedReductions.SREDC (W32.to_sint z*x) %% 8380417 =
    (x*decode z) %% 8380417.
proof.
move=> Ha Hz Hx.
apply MLDSAArithmetic.multiply_correct; first exact Hz.
by move: Ha; rewrite /admissible; smt().
qed.

lemma butterfly_contract (z lo hi t : W32.t) :
  admissible => -8380417 <= W32.to_sint z < 8380417 =>
  -input_limit <= W32.to_sint lo < input_limit =>
  -input_limit <= W32.to_sint hi < input_limit =>
  W32.to_sint t = MLDSAArithmetic.SignedReductions.SREDC (W32.to_sint z * W32.to_sint hi) =>
  bounded (W32.to_sint (lo+t)) /\ bounded (W32.to_sint (lo-t)) /\
  W32.to_sint (lo+t) %% 8380417 =
    (W32.to_sint lo + W32.to_sint hi * decode z) %% 8380417 /\
  W32.to_sint (lo-t) %% 8380417 =
    (W32.to_sint lo - W32.to_sint hi * decode z) %% 8380417.
proof.
move=> Ha Hz Hl Hh Ht.
have [Hb Hc] := multiply_bound z (W32.to_sint hi) Ha Hz Hh.
have Tb : -8380417 <= W32.to_sint t < 8380417 by rewrite Ht.
have Tc : W32.to_sint t %% 8380417 = (W32.to_sint hi*decode z) %% 8380417 by rewrite Ht.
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
rewrite /observe  /update_pair
 get_set32 1:Hj ifF 1:/#.
by rewrite get_set32 1:Hw ifF 1:/#.
qed.

lemma update_low (a : BArray1024.t) (j width : int) (lo hi : W32.t) :
  0 <= j < 256 => 0 < width =>
  BArray1024.get32 (update_pair a j width lo hi) j = lo.
proof. move=> Hj Hw; by rewrite /update_pair get_set32 1:Hj /=. qed.

lemma update_high (a : BArray1024.t) (j width : int) (lo hi : W32.t) :
  0 <= j < 256 => 0 <= j+width < 256 => 0 < width =>
  BArray1024.get32 (update_pair a j width lo hi) (j+width) = hi.
proof.
move=> Hj Hjw Hw; rewrite /update_pair get_set32 1:Hj ifF 1:/#.
by rewrite get_set32 1:Hjw /=.
qed.

lemma concrete_progress_step (ap a : BArray1024.t) (base width k : int)
    (z t : W32.t) :
  admissible => 0 <= base => 0 <= k < width => base+2*width <= 256 =>
  block_input ap base width => -8380417 <= W32.to_sint z < 8380417 =>
  Shared.pair_progress ap a base width k (decode z) =>
  W32.to_sint t = MLDSAArithmetic.SignedReductions.SREDC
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
+ rewrite /Shared.pair /= /observe .
  have E : base+width+k = base+k+width by ring.
  rewrite E update_low 1:/# 1:/# update_high 1:/# 1:/# 1:/#.
  rewrite -E.
  exact (butterfly_contract z (BArray1024.get32 a (base+k))
    (BArray1024.get32 a (base+width+k)) t Ha Hz Hl Hh Ht).
have E : base+k+width = base+width+k by ring.
rewrite -E.
apply update_frame; smt().
qed.

lemma block_functional (ap:BArray1024.t) (base width:int) (z:W32.t) :
  admissible => 0<=base => 0<width => base+2*width<=256 =>
  block_input ap base width => -8380417<=W32.to_sint z<8380417 =>
  hoare [MLDSALayerView.block :
    rp=ap /\ start=base /\ len=width /\ zeta_word=z ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width].
proof.
move=> Ha Hb Hw Hn Hinput Hz.
proc.
seq 2 : (rp=ap /\ start=base /\ len=width /\ zeta_word=z /\ j=base /\ limit=base+width).
+ auto => />.
while (base<=j<=base+width /\ start=base /\ len=width /\ zeta_word=z /\
       limit=base+width /\ Shared.pair_progress ap rp base width (j-base) (decode z));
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
ecall (MLDSAArithmetic.target_reduce_exact
  (W32.to_sint (BArray1024.get32 rp (j+width))*W32.to_sint z)).
wp; skip => /> &hr Hj0 Hj1 Hprefix Hkeep Hloop.
rewrite MLDSAArithmetic.signed_product.
split; first done.
move=> _ t0 Ht.
have Hprogress : Shared.pair_progress ap rp{hr} base width (j{hr}-base) (decode z)
  by split; assumption.
have Hk : 0<=j{hr}-base<width by smt().
have H := concrete_progress_step ap rp{hr} base width (j{hr}-base) z t0
  Ha Hb Hk Hn Hinput Hz Hprogress _.
+ move: Ht; rewrite /observe; smt().
split; first smt().
move: H; rewrite /update_pair get_set32 1:/# ifF 1:/#; smt().
qed.

lemma block_control_total (base width:int) :
  0<=width =>
  phoare [MLDSALayerView.block : start=base /\ len=width ==>
    res.`2=base+width] = 1%r.
proof.
move=> Hw.
proc.
while (start=base /\ len=width /\ limit=base+width /\ base<=j<=base+width)
      (base+width-j); last first.
+ auto => />; smt().
move=> remaining.
wp; call MLDSAArithmetic.target_reduce_lossless.
auto => />; smt().
qed.

lemma block_call (ap:BArray1024.t) (base width:int) (z:W32.t) :
  hoare [MLDSALayerView.block :
    rp=ap /\ start=base /\ len=width /\ zeta_word=z /\
    admissible /\ 0<=base /\ 0<width /\ base+2*width<=256 /\
    block_input ap base width /\ -8380417<=W32.to_sint z<8380417 ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2=base+width].
proof.
case (admissible /\ 0<=base /\ 0<width /\ base+2*width<=256 /\
      block_input ap base width /\ -8380417<=W32.to_sint z<8380417) => H;
  last by exfalso => /#.
have [Ha [Hb [Hw [Hn [Hi Hz]]]]] := H.
by conseq (block_functional ap base width z Ha Hb Hw Hn Hi Hz) => /#.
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


lemma view_layer_functional (ap:BArray1024.t) (width count counter:int) :
  admissible => 0<width => 2*width*count=256 =>
  -1<=counter => counter+count<256 => twiddles_valid counter count => input_bound ap =>
  hoare [MLDSALayerView.layer : rp=ap /\ len=width /\ blocks=count /\ zetasctr=counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=counter+count].
proof.
move=> Ha Hw Hn Hcounter Htable Hz Hinput.
proc.
while (len=width /\ blocks=count /\ 0<=round<=count /\ zetasctr=counter+round /\
       Shared.stage_progress ap rp width round (roots counter) /\
       output_before rp (2*width*round)); last first.
+ auto => />.
  split.
  - have H0 := Shared.progress_zero ap width (roots counter).
    rewrite /output_before; smt().
  move=> rounds rp0 Hexit Hlo Hhi Hdone Hsuffix Hbounds.
  have E : rounds=count by smt().
  split.
  - rewrite /Shared.stage; smt().
  split.
  - move: Hbounds; rewrite E Hn /output_bound; done.
  smt().
wp.
ecall (block_call rp start width zeta_word).
wp; skip => /> &hr Hlo Hhi Hdone Hsuffix Hbounds Hloop.
have Hi : 0<=round{hr}<count by smt().
have [Hb He] := geometry width count round{hr} Hw Hn Hi.
have Hp : Shared.stage_progress ap rp{hr} width round{hr} (roots counter)
  by split; assumption.
have Hbi := input_from_progress ap rp{hr} width count round{hr} counter
  Hw Hn Hi Hinput Hp.
have Htw := Hz round{hr} Hi.
split.
+ split; first exact Hb.
  split; first exact He.
  split; first exact Hbi.
  by move: Htw; rewrite /twiddle; smt().
move=> _ _ _ _ _ _ _ _ _ _ result Hcur Hframe Hstop.
have Er : decode (BArray1024.get32 MLDSARefTarget.zETAS_TIMES_MONTGOMERY_R
  (counter+round{hr}+1))=roots counter round{hr} by rewrite /roots /twiddle.
have Hnext := layer_progress_step ap rp{hr} result.`1 width count round{hr}
  counter Hw Hn Hi Hp Hbounds _ Hframe.
+ by move: Hcur; rewrite Er.
split; first smt().
split; first smt().
have [[Hdp Hsp] Hbp] := Hnext.
split.
+ split.
  - move=> b Hb0 Hb1; apply Hdp; by split.
  move=> j Hj0 Hj1; apply Hsp; by split.
exact Hbp.
qed.

lemma view_layer_control_total (width count counter:int) :
  0<width => 2*width*count=256 =>
  phoare [MLDSALayerView.layer : len=width /\ blocks=count /\ zetasctr=counter ==>
    res.`2=counter+count] = 1%r.
proof.
move=> Hw Hn.
have Hcount : 0<count by smt().
have Hw0 : 0<=width by smt().
proc.
while (len=width /\ blocks=count /\ 0<=round<=count /\ zetasctr=counter+round)
      (count-round); last first.
+ auto => />; smt().
move=> remaining.
wp.
ecall (block_control_total start width Hw0).
auto => />; smt().
qed.

lemma view_layer_total (ap:BArray1024.t) (width count counter:int) :
  admissible => 0<width => 2*width*count=256 =>
  -1<=counter => counter+count<256 => twiddles_valid counter count => input_bound ap =>
  phoare [MLDSALayerView.layer : rp=ap /\ len=width /\ blocks=count /\ zetasctr=counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=counter+count] = 1%r.
proof.
move=> Ha Hw Hn Hc Ht Hz Hi.
by conseq (view_layer_control_total width count counter Hw Hn)
  (view_layer_functional ap width count counter Ha Hw Hn Hc Ht Hz Hi).
qed.

lemma layer_functional (ap:BArray1024.t) (layer width count counter:int) :
  admissible => 0<width => 2*width*count=256 =>
  (1 `<<` layer)=width => (128 `|>>` layer)=count =>
  -1<=counter => counter+count<256 => twiddles_valid counter count => input_bound ap =>
  hoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int counter /\ lAYER=layer ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=W64.of_int (counter+count)].
proof.
move=> Ha Hw Hn Hshift Hrounds Hc Ht Hz Hi.
conseq (MLDSALayerSource.actual_layer_equiv layer width count counter
  Hw Hn Hshift Hrounds Hc Ht)
  (view_layer_functional ap width count counter Ha Hw Hn Hc Ht Hz Hi) => //.
+ move=> &m Hpre; exists (ap,counter,width,count); smt().
smt().
qed.

lemma layer_control_total (layer width count counter:int) :
  0<width => 2*width*count=256 =>
  (1 `<<` layer)=width => (128 `|>>` layer)=count =>
  -1<=counter => counter+count<256 =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    zeta_i=W64.of_int counter /\ lAYER=layer ==>
    res.`2=W64.of_int (counter+count)] = 1%r.
proof.
move=> Hw Hn Hshift Hrounds Hc Ht.
conseq (MLDSALayerSource.actual_layer_equiv layer width count counter
  Hw Hn Hshift Hrounds Hc Ht)
  (view_layer_control_total width count counter Hw Hn) => //.
+ move=> &m Hpre; exists (polynomial{m},counter,width,count); smt().
smt().
qed.

lemma layer_total (ap:BArray1024.t) (layer width count counter:int) :
  admissible => 0<width => 2*width*count=256 =>
  (1 `<<` layer)=width => (128 `|>>` layer)=count =>
  -1<=counter => counter+count<256 => twiddles_valid counter count => input_bound ap =>
  phoare [MLDSARefTarget.M.polynomial____ntt_at_layer :
    polynomial=ap /\ zeta_i=W64.of_int counter /\ lAYER=layer ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2=W64.of_int (counter+count)] = 1%r.
proof.
move=> Ha Hw Hn Hshift Hrounds Hc Ht Hz Hi.
by conseq (layer_control_total layer width count counter Hw Hn Hshift Hrounds Hc Ht)
  (layer_functional ap layer width count counter Ha Hw Hn Hshift Hrounds Hc Ht Hz Hi).
qed.

end LayerBounds.
