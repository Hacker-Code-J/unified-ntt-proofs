(* M20 R3 adapter: shared instantiation of the frozen InverseBufferContract for
   the NTRU+768 W16-in-BArray1536 buffer, constant bound [-3457,3457). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 InverseBufferContract.
import Ring.IntID IntOrder.

op observe (a : BArray1536.t) (i : int) = W16.to_sint (BArray1536.get16 a i).
op bounded (x : int) : bool = -3457 <= x < 3457.
op input_bound (a : BArray1536.t) : bool = forall i, 0 <= i < 768 => bounded (observe a i).
op block_input (a : BArray1536.t) (base width : int) : bool =
  forall j, base <= j < base + 2 * width => bounded (observe a j).

clone InverseBuffer as Shared with
  type buffer <- BArray1536.t,
  op observe <- observe,
  op n <- 768,
  op q <- 3457,
  op half <- 1,
  op bounded <- bounded.

lemma get_set16 (a : BArray1536.t) (i j : int) (w : W16.t) :
  0 <= i < 768 => BArray1536.get16 (BArray1536.set16 a i w) j =
    if i = j then w else BArray1536.get16 a j.
proof.
move=> Hi.
change (BArray1536.get16d (BArray1536.set16d a (2 * i) w) (2 * j) =
  if i = j then w else BArray1536.get16d a (2 * j)).
by rewrite BArray1536.get_set16E 1:/# 1:/#.
qed.

op update_pair (a : BArray1536.t) (j width : int) (lo hi : W16.t) =
  BArray1536.set16 (BArray1536.set16 a j lo) (j + width) hi.

lemma update_frame (a : BArray1536.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 768 => 0 <= j + width < 768 =>
  Shared.frame_except a (update_pair a j width lo hi) j (j + width).
proof.
move=> Hj Hw k Hk Hne0 Hne1.
rewrite /observe /update_pair get_set16 1:Hw ifF 1:/#.
by rewrite get_set16 1:Hj ifF 1:/#.
qed.

lemma update_low (a : BArray1536.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 768 => 0 <= j + width < 768 => 0 < width =>
  BArray1536.get16 (update_pair a j width lo hi) j = lo.
proof.
move=> Hj Hjw Hw.
by rewrite /update_pair get_set16 1:Hjw ifF 1:/# get_set16 1:Hj /=.
qed.

lemma update_high (a : BArray1536.t) (j width : int) (lo hi : W16.t) :
  0 <= j < 768 => 0 <= j + width < 768 => 0 < width =>
  BArray1536.get16 (update_pair a j width lo hi) (j + width) = hi.
proof. by move=> Hj Hjw Hw; rewrite /update_pair get_set16 1:Hjw /=. qed.

lemma uint_small (x : int) : 0 <= x < 18446744073709551616 => W64.to_uint (W64.of_int x) = x.
proof. by move=> Hx; rewrite W64.of_uintK modz_small. qed.
