(* M20 R2 adapter: ML-KEM ref inverse block/layer correctness by instantiating
   the frozen InverseBufferContract (unchanged) with the W16-in-BArray512
   observation; one constant coefficient bound [-6658,6658) for all layers. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray256 BArray512 R2Target MLKEMInverseArithmetic.
require import MLKEMInverseView InverseBufferContract.
import Ring.IntID IntOrder.

op observe (a : BArray512.t) (i : int) = W16.to_sint (BArray512.get16 a i).
op twiddle (i : int) = BArray256.get16 R2Target.jzetas_inv i.
op roots (counter : int) : int -> int = fun b => decode (twiddle (counter + b)).
op twiddles_valid (counter count : int) =
  forall b, 0 <= b < count => -3329 <= W16.to_sint (twiddle (counter + b)) < 3329.

lemma get_set16 (a : BArray512.t) (i j : int) (w : W16.t) :
  0 <= i < 256 => BArray512.get16 (BArray512.set16 a i w) j =
    if i = j then w else BArray512.get16 a j.
proof.
move=> Hi.
change (BArray512.get16d (BArray512.set16d a (2 * i) w) (2 * j) =
  if i = j then w else BArray512.get16d a (2 * j)).
by rewrite BArray512.get_set16E 1:/# 1:/#.
qed.

lemma geometry (width count i : int) :
  0 < width => 2 * width * count = 256 => 0 <= i < count =>
  0 <= 2 * width * i /\ 2 * width * i + 2 * width <= 256.
proof.
move=> Hw Hn Hi; split.
+ apply IntOrder.mulr_ge0; smt().
have H : 2 * width * (i + 1) <= 2 * width * count.
+ apply IntOrder.ler_wpmul2l; smt().
have E : 2 * width * (i + 1) = 2 * width * i + 2 * width by ring.
smt().
qed.

op bounded (x : int) : bool = -6658 <= x < 6658.
op input_bound (a : BArray512.t) : bool = forall i, 0 <= i < 256 => bounded (observe a i).
op block_input (a : BArray512.t) (base width : int) : bool =
  forall j, base <= j < base + 2 * width => bounded (observe a j).

clone InverseBuffer as Shared with
  type buffer <- BArray512.t,
  op observe <- observe,
  op n <- 256,
  op q <- 3329,
  op half <- 1,
  op bounded <- bounded.

op update_pair (a : BArray512.t) (j width : int) (lo hi : W16.t) =
  BArray512.set16 (BArray512.set16 a j lo) (j + width) hi.

lemma update_frame (a : BArray512.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 256 => 0 <= j + width < 256 =>
  Shared.frame_except a (update_pair a j width lo hi) j (j + width).
proof.
move=> Hj Hw k Hk Hne0 Hne1.
rewrite /observe /update_pair get_set16 1:Hw ifF 1:/#.
by rewrite get_set16 1:Hj ifF 1:/#.
qed.

lemma update_low (a : BArray512.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 256 => 0 <= j + width < 256 => 0 < width =>
  BArray512.get16 (update_pair a j width lo hi) j = lo.
proof.
move=> Hj Hjw Hw.
by rewrite /update_pair get_set16 1:Hjw ifF 1:/# get_set16 1:Hj /=.
qed.

lemma update_high (a : BArray512.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 256 => 0 <= j + width < 256 => 0 < width =>
  BArray512.get16 (update_pair a j width lo hi) (j + width) = hi.
proof. by move=> Hj Hjw Hw; rewrite /update_pair get_set16 1:Hjw /=. qed.

lemma concrete_progress_step (ap a : BArray512.t) (base width k : int) (z m t : W16.t) :
  0 <= base => 0 <= k < width => base + 2 * width <= 256 =>
  block_input ap base width => -3329 <= W16.to_sint z < 3329 =>
  Shared.pair_progress ap a base width k (decode z) =>
  W16.to_sint m = bar (W16.to_sint (BArray512.get16 a (base + width + k) + BArray512.get16 a (base + k))) =>
  W16.to_sint t = red (W16.to_sint (BArray512.get16 a (base + k) - BArray512.get16 a (base + width + k)) *
    W16.to_sint z) =>
  Shared.pair_progress ap (update_pair a (base + k) width m t) base width (k + 1) (decode z).
proof.
move=> Hbase Hk Hn Hinput Hz Hprogress Hm Ht.
have [_ Hkeep] := Hprogress.
have E0 := Hkeep (base + k) _ _ _; first 3 smt().
have E1 := Hkeep (base + width + k) _ _ _; first 3 smt().
have Hl : -6658 <= observe a (base + k) < 6658.
+ rewrite E0; apply Hinput; smt().
have Hh : -6658 <= observe a (base + width + k) < 6658.
+ rewrite E1; apply Hinput; smt().
have Hc := butterfly_contract z (BArray512.get16 a (base + k))
  (BArray512.get16 a (base + width + k)) m t Hz Hl Hh Hm Ht.
apply (Shared.pair_progress_step ap a (update_pair a (base + k) width m t)
  base width k (decode z)); first 3 assumption.
+ exact Hprogress.
+ rewrite /Shared.pair /= /observe.
  have E : base + width + k = base + k + width by ring.
  rewrite E update_low 1:/# 1:/# 1:/# update_high 1:/# 1:/# 1:/#.
  rewrite -E /bounded.
  move: Hc; rewrite /observe; smt().
have E : base + k + width = base + width + k by ring.
rewrite -E.
apply update_frame; smt().
qed.

lemma block_functional (ap : BArray512.t) (base width : int) (z : W16.t) :
  0 <= base => 0 < width => base + 2 * width <= 256 =>
  block_input ap base width => -3329 <= W16.to_sint z < 3329 =>
  hoare [MLKEMInverseView.block :
    rp = ap /\ start = base /\ len = width /\ zeta_0 = z ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2 = base + width].
proof.
move=> Hb Hw Hn Hinput Hz.
proc.
seq 3 : (rp = ap /\ start = base /\ len = width /\ zeta_0 = z /\
         j = base /\ cmp = base + width).
+ by auto.
while (base <= j <= base + width /\ start = base /\ len = width /\ zeta_0 = z /\
       cmp = base + width /\ Shared.pair_progress ap rp base width (j - base) (decode z));
  last first.
+ skip => />.
  split.
  - smt(Shared.pair_progress_zero).
  move=> j0 rp0 Hexit Hlo Hhi Hprefix Hkeep.
  have Ej : j0 = base + width by smt().
  split.
  - by move: Hprefix; rewrite Ej (_ : base + width - base = width) 1:/#.
  split; last exact Ej.
  move=> i Hi Hfar; apply Hkeep; smt().
wp.
ecall (fqmul_exact (W16.to_sint t) (W16.to_sint zeta_0)).
wp.
ecall (barrett_exact (W16.to_sint m)).
wp; skip => /> &hr Hj0 Hj1 Hprefix Hkeep Hloop m0 Hm t0 Ht.
have Hprogress : Shared.pair_progress ap rp{hr} base width (j{hr} - base) (decode z)
  by split; assumption.
have Hk : 0 <= j{hr} - base < width by smt().
have Hjj : 0 <= j{hr} < 256 by smt().
have Hrd : BArray512.get16 (BArray512.set16 rp{hr} j{hr} m0) (j{hr} + width) =
  BArray512.get16 rp{hr} (j{hr} + width) by rewrite get_set16 1:// ifF 1:/#.
have H := concrete_progress_step ap rp{hr} base width (j{hr} - base) z m0 t0
  Hb Hk Hn Hinput Hz Hprogress _ _.
+ by rewrite Hm (_ : base + (j{hr} - base) = j{hr}) 1:/#
     (_ : base + width + (j{hr} - base) = j{hr} + width) 1:/#.
+ by rewrite Ht (_ : base + (j{hr} - base) = j{hr}) 1:/#
     (_ : base + width + (j{hr} - base) = j{hr} + width) 1:/#.
split; first smt().
move: H.
rewrite (_ : base + (j{hr} - base) = j{hr}) 1:/# /update_pair.
by rewrite (_ : j{hr} + 1 - base = j{hr} - base + 1) 1:/#; case.
qed.

lemma block_control_total (base width : int) :
  0 <= width =>
  phoare [MLKEMInverseView.block : start = base /\ len = width ==>
    res.`2 = base + width] = 1%r.
proof.
move=> Hw.
proc.
while (start = base /\ len = width /\ cmp = base + width /\ base <= j <= base + width)
      (base + width - j); last first.
+ auto => />; smt().
move=> remaining.
wp; call fqmul_lossless; wp; call barrett_lossless.
auto => />; smt().
qed.

lemma block_call (ap : BArray512.t) (base width : int) (z : W16.t) :
  hoare [MLKEMInverseView.block :
    rp = ap /\ start = base /\ len = width /\ zeta_0 = z /\
    0 <= base /\ 0 < width /\ base + 2 * width <= 256 /\
    block_input ap base width /\ -3329 <= W16.to_sint z < 3329 ==>
    Shared.prefix ap res.`1 base width width (decode z) /\
    Shared.block_frame ap res.`1 base width /\ res.`2 = base + width].
proof.
case (0 <= base /\ 0 < width /\ base + 2 * width <= 256 /\
      block_input ap base width /\ -3329 <= W16.to_sint z < 3329) => H;
  last by exfalso => /#.
have [Hb [Hw [Hn [Hi Hz]]]] := H.
by conseq (block_functional ap base width z Hb Hw Hn Hi Hz) => /#.
qed.

op output_before (rp : BArray512.t) (stop : int) : bool =
  forall j, 0 <= j < stop => bounded (observe rp j).
op output_bound (rp : BArray512.t) : bool = output_before rp 256.

lemma prefix_full_bounds (ap rp : BArray512.t) (base width root j : int) :
  0 < width => base <= j < base + 2 * width =>
  Shared.prefix ap rp base width width root => bounded (observe rp j).
proof.
move=> Hw Hj Hp.
case (j < base + width) => Hhalf.
+ have H := Hp (j - base) _; first smt().
  rewrite /Shared.pair in H; smt().
have H := Hp (j - base - width) _; first smt().
rewrite /Shared.pair in H; smt().
qed.

lemma input_from_progress (ap rp : BArray512.t) (width count i counter : int) :
  0 < width => 2 * width * count = 256 => 0 <= i < count => input_bound ap =>
  Shared.stage_progress ap rp width i (roots counter) =>
  block_input rp (2 * width * i) width.
proof.
move=> Hw Hn Hi Hinput [_ Hsuffix] j Hj.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
have E := Hsuffix j _; first smt().
rewrite E; apply Hinput; smt().
qed.

lemma layer_progress_step (ap before after : BArray512.t) (width count i counter : int) :
  0 < width => 2 * width * count = 256 => 0 <= i < count =>
  Shared.stage_progress ap before width i (roots counter) =>
  output_before before (2 * width * i) =>
  Shared.prefix before after (2 * width * i) width width (roots counter i) =>
  Shared.block_frame before after (2 * width * i) width =>
  Shared.stage_progress ap after width (i + 1) (roots counter) /\
  output_before after (2 * width * (i + 1)).
proof.
move=> Hw Hn Hi Hp Hb Hcur Hframe.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
split.
+ apply (Shared.progress_step ap before after width i (roots counter)); smt().
move=> j Hj.
case (j < 2 * width * i) => Hpast.
+ have E := Hframe j _ _; first 2 smt().
  rewrite E; apply Hb; smt().
have Hjcur : 2 * width * i <= j < 2 * width * i + 2 * width by smt().
exact (prefix_full_bounds before after (2 * width * i) width (roots counter i) j Hw Hjcur Hcur).
qed.

lemma layer_functional (ap : BArray512.t) (width count counter : int) :
  0 < width => 2 * width * count = 256 =>
  0 <= counter => counter + count <= 256 => twiddles_valid counter count =>
  input_bound ap =>
  hoare [MLKEMInverseView.layer :
    rp = ap /\ len = width /\ blocks = count /\ zetasctr = counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2 = counter + count].
proof.
move=> Hw Hn Hc0 Hc1 Hz Hinput.
proc.
while (len = width /\ blocks = count /\ 0 <= round <= count /\ zetasctr = counter + round /\
       Shared.stage_progress ap rp width round (roots counter) /\
       output_before rp (2 * width * round)); last first.
+ auto => />.
  split.
  - have H0 := Shared.progress_zero ap width (roots counter).
    rewrite /output_before; smt().
  move=> rounds rp0 Hexit Hlo Hhi Hdone Hsuffix Hbounds.
  have E : rounds = count by smt().
  split.
  - rewrite /Shared.stage; smt().
  split.
  - move: Hbounds; rewrite E Hn /output_bound; done.
  smt().
wp.
ecall (block_call rp start width zeta_0).
wp; skip => /> &hr Hlo Hhi Hdone Hsuffix Hbounds Hloop.
have Hi : 0 <= round{hr} < count by smt().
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
  by move: Htw; rewrite /twiddle.
move=> _ _ _ _ _ _ result Hcur Hframe Hstop.
have Er : decode (BArray256.get16 R2Target.jzetas_inv (counter + round{hr})) =
  roots counter round{hr} by rewrite /roots /twiddle.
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

lemma layer_control_total (width count counter : int) :
  0 < width => 2 * width * count = 256 =>
  phoare [MLKEMInverseView.layer : len = width /\ blocks = count /\ zetasctr = counter ==>
    res.`2 = counter + count] = 1%r.
proof.
move=> Hw Hn.
have Hcount : 0 < count by smt().
have Hw0 : 0 <= width by smt().
proc.
while (len = width /\ blocks = count /\ 0 <= round <= count /\ zetasctr = counter + round)
      (count - round); last first.
+ auto => />; smt().
move=> remaining.
wp.
ecall (block_control_total start width Hw0).
auto => />; smt().
qed.

lemma layer_total (ap : BArray512.t) (width count counter : int) :
  0 < width => 2 * width * count = 256 =>
  0 <= counter => counter + count <= 256 => twiddles_valid counter count =>
  input_bound ap =>
  phoare [MLKEMInverseView.layer :
    rp = ap /\ len = width /\ blocks = count /\ zetasctr = counter ==>
    Shared.stage ap res.`1 width count (roots counter) /\ output_bound res.`1 /\
    res.`2 = counter + count] = 1%r.
proof.
move=> Hw Hn Hc0 Hc1 Hz Hi.
by conseq (layer_control_total width count counter Hw Hn)
  (layer_functional ap width count counter Hw Hn Hc0 Hc1 Hz Hi).
qed.

