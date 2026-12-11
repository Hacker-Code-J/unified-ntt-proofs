(* M20 R3 adapter: stage-level helpers for the explicit block-call radix-2
   inverse stages (n = 768), on top of the frozen InverseBufferContract. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 NTRUInverseArithmetic NTRUInverseRadix2Common.
import Ring.IntID IntOrder.

op output_before (rp : BArray1536.t) (stop : int) : bool =
  forall j, 0 <= j < stop => bounded (observe rp j).

lemma geometry (width count i : int) :
  0 < width => 2 * width * count = 768 => 0 <= i < count =>
  0 <= 2 * width * i /\ 2 * width * i + 2 * width <= 768.
proof.
move=> Hw Hn Hi; split.
+ apply IntOrder.mulr_ge0; smt().
have H : 2 * width * (i + 1) <= 2 * width * count.
+ apply IntOrder.ler_wpmul2l; smt().
smt().
qed.

lemma prefix_full_bounds (ap rp : BArray1536.t) (base width root j : int) :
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

lemma input_from_progress (ap rp : BArray1536.t) (width count i : int) (roots : int -> int) :
  0 < width => 2 * width * count = 768 => 0 <= i < count => input_bound ap =>
  Shared.stage_progress ap rp width i roots => block_input rp (2 * width * i) width.
proof.
move=> Hw Hn Hi Hinput [_ Hsuffix] j Hj.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
have E := Hsuffix j _; first smt().
rewrite E; apply Hinput; smt().
qed.

lemma layer_progress_step (ap before after : BArray1536.t) (width count i : int) (roots : int -> int) :
  0 < width => 2 * width * count = 768 => 0 <= i < count =>
  Shared.stage_progress ap before width i roots =>
  output_before before (2 * width * i) =>
  Shared.prefix before after (2 * width * i) width width (roots i) =>
  Shared.block_frame before after (2 * width * i) width =>
  Shared.stage_progress ap after width (i + 1) roots /\
  output_before after (2 * width * (i + 1)).
proof.
move=> Hw Hn Hi Hp Hb Hcur Hframe.
have [Hbase Hend] := geometry width count i Hw Hn Hi.
split.
+ apply (Shared.progress_step ap before after width i roots); smt().
move=> j Hj.
case (j < 2 * width * i) => Hpast.
+ have E := Hframe j _ _; first 2 smt().
  rewrite E; apply Hb; smt().
have Hjcur : 2 * width * i <= j < 2 * width * i + 2 * width by smt().
exact (prefix_full_bounds before after (2 * width * i) width (roots i) j Hw Hjcur Hcur).
qed.

lemma stage_finish (ap rp : BArray1536.t) (width count : int) (roots : int -> int) :
  0 < width => 2 * width * count = 768 =>
  Shared.stage_progress ap rp width count roots => output_before rp (2 * width * count) =>
  Shared.stage ap rp width count roots /\ input_bound rp.
proof.
move=> Hw Hn [Hd _] Hb.
split; first by move=> b Hb0; apply Hd.
by move=> j Hj; apply Hb; smt().
qed.
