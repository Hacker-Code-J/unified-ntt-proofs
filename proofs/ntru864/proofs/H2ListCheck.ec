(* M21 H2 adapter: computable list checks for split-tree certificates.
   sqchk xs ys holds when xs has two entries per entry y of ys and each squares
   to y modulo 3457; cubechk is the three-entry cube analogue. The soundness
   lemmas are proved once; instances are closed by evaluating the check. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord.
import Ring.IntID IntOrder.

op sqchk (xs ys : int list) : bool =
  with ys = [] => true
  with ys = y :: ys' =>
    (nth 0 xs 0 * nth 0 xs 0 - y) %% 3457 = 0 /\
    (nth 0 xs 1 * nth 0 xs 1 - y) %% 3457 = 0 /\ sqchk (drop 2 xs) ys'.

op cubechk (xs ys : int list) : bool =
  with ys = [] => true
  with ys = y :: ys' =>
    (nth 0 xs 0 * nth 0 xs 0 * nth 0 xs 0 - y) %% 3457 = 0 /\
    (nth 0 xs 1 * nth 0 xs 1 * nth 0 xs 1 - y) %% 3457 = 0 /\
    (nth 0 xs 2 * nth 0 xs 2 * nth 0 xs 2 - y) %% 3457 = 0 /\ cubechk (drop 3 xs) ys'.

lemma sqchk_sound (ys xs : int list) (j : int) :
  sqchk xs ys => 0 <= j < 2 * size ys =>
  (nth 0 xs j * nth 0 xs j - nth 0 ys (j %/ 2)) %% 3457 = 0.
proof.
elim: ys xs j => [|y ys IH] xs j /=; first smt(size_ge0).
move=> [H0 [H1 Hr]] Hj.
case (j < 2) => Hlt.
+ case (j = 0) => [->|Hn]; first done.
  by have -> : j = 1 by smt().
have Hjj : 0 <= j - 2 < 2 * size ys by smt().
have E1 : nth 0 (drop 2 xs) (j - 2) = nth 0 xs j.
+ by rewrite nth_drop 1:// 1:/#; congr; ring.
by rewrite ifF 1:/# (_ : j %/ 2 - 1 = (j - 2) %/ 2) 1:/# -E1; apply IH.
qed.

lemma cubechk_sound (ys xs : int list) (j : int) :
  cubechk xs ys => 0 <= j < 3 * size ys =>
  (nth 0 xs j * nth 0 xs j * nth 0 xs j - nth 0 ys (j %/ 3)) %% 3457 = 0.
proof.
elim: ys xs j => [|y ys IH] xs j /=; first smt(size_ge0).
move=> [H0 [H1 [H2 Hr]]] Hj.
case (j < 3) => Hlt.
+ case (j = 0) => [->|Hn0]; first done.
  case (j = 1) => [->|Hn1]; first done.
  by have -> : j = 2 by smt().
have Hjj : 0 <= j - 3 < 3 * size ys by smt().
have E1 : nth 0 (drop 3 xs) (j - 3) = nth 0 xs j.
+ by rewrite nth_drop 1:// 1:/#; congr; ring.
by rewrite ifF 1:/# (_ : j %/ 3 - 1 = (j - 3) %/ 3) 1:/# -E1; apply IH.
qed.

op pmchk (ls zs : int list) : bool =
  with zs = [] => true
  with zs = z :: zs' =>
    (nth 0 ls 0 - z) %% 3457 = 0 /\ (nth 0 ls 1 + z) %% 3457 = 0 /\ pmchk (drop 2 ls) zs'.

lemma pmchk_sound (zs ls : int list) (b : int) :
  pmchk ls zs => 0 <= b < size zs =>
  (nth 0 ls (2 * b) - nth 0 zs b) %% 3457 = 0 /\ (nth 0 ls (2 * b + 1) + nth 0 zs b) %% 3457 = 0.
proof.
elim: zs ls b => [|z zs IH] ls b /=; first smt(size_ge0).
move=> [H0 [H1 Hr]] Hb.
case (b = 0) => [->|Hn]; first by split.
have Hbb : 0 <= b - 1 < size zs by smt().
have [R0 R1] := IH (drop 2 ls) (b - 1) Hr Hbb.
have E0 : nth 0 (drop 2 ls) (2 * (b - 1)) = nth 0 ls (2 * b).
+ by rewrite nth_drop 1:// 1:/#; congr; ring.
have E1 : nth 0 (drop 2 ls) (2 * (b - 1) + 1) = nth 0 ls (2 * b + 1).
+ by rewrite nth_drop 1:// 1:/#; congr; ring.
by rewrite -E0 -E1; split.
qed.

op dchk (ws : W16.t list) (ds : int list) : bool =
  with ws = [] => true
  with ws = w :: ws' => (W16.to_sint w * 2775) %% 3457 = nth 0 ds 0 /\ dchk ws' (drop 1 ds).

lemma dchk_sound (ws : W16.t list) (ds : int list) (i : int) :
  dchk ws ds => 0 <= i < size ws => (W16.to_sint (nth W16.zero ws i) * 2775) %% 3457 = nth 0 ds i.
proof.
elim: ws ds i => [|w ws IH] ds i /=; first smt(size_ge0).
move=> [H0 Hr] Hi.
case (i = 0) => [->|Hn]; first done.
have := IH (drop 1 ds) (i - 1) Hr _; first smt().
by rewrite nth_drop 1:// 1:/# (_ : 1 + (i - 1) = i) 1:#ring.
qed.

op uchk (us ds : int list) : bool =
  with us = [] => true
  with us = u :: us' => (W16.smod (u %% 65536) * 2775) %% 3457 = nth 0 ds 0 /\ uchk us' (drop 1 ds).

lemma uchk_sound (us ds : int list) (i : int) :
  uchk us ds => 0 <= i < size us => (W16.smod (nth 0 us i %% 65536) * 2775) %% 3457 = nth 0 ds i.
proof.
elim: us ds i => [|u us IH] ds i /=; first smt(size_ge0).
move=> [H0 Hr] Hi.
case (i = 0) => [->|Hn]; first done.
have := IH (drop 1 ds) (i - 1) Hr _; first smt().
by rewrite nth_drop 1:// 1:/# (_ : 1 + (i - 1) = i) 1:#ring.
qed.
