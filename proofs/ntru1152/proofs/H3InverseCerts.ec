(* M22 H3 (ported by port_h3.py from M21 H2) adapter: inverse-root certificates for the H2 inverse layers.
   Radix-2: zdec(k0 + b) * (- zdec(kinv - b)) = 1 (kinv = k0 + cnt - 1), closed by
   evaluating a computable mirror check over the integer table. Radix-3: the
   MixedInverse.ternary_cancel conditions, by evaluation per block. *)
require import AllCore IntDiv List Ring StdOrder.
require import Radix2ButterflyAlgebra ScaledInverseAlgebra MixedInverse.
require import H2LeafPoints H3TableBridge.
import Ring.IntID IntOrder.

op mchk (xs ys : int list) : bool =
  with xs = [] => true
  with xs = x :: xs' => (x * nth 0 ys 0 + 1) %% 3457 = 0 /\ mchk xs' (behead ys).

lemma mchk_sound (xs ys : int list) (i : int) :
  mchk xs ys => 0 <= i < size xs => (nth 0 xs i * nth 0 ys i + 1) %% 3457 = 0.
proof.
elim: xs ys i => [|x xs IH] ys i /=; first smt(size_ge0).
move=> [H0 Hr] Hi.
case (i = 0) => [->|Hn]; first done.
have := IH (behead ys) (i - 1) Hr _; first smt().
by rewrite nth_behead 1:/# (_ : i - 1 + 1 = i) 1:#ring.
qed.

lemma ucert_of (k0 kinv cnt : int) : 0 <= k0 => 0 < cnt => k0 + cnt <= 288 => kinv = k0 + cnt - 1 =>
  mchk (take cnt (drop k0 zdl)) (rev (take cnt (drop k0 zdl))) =>
  unit_stage_certificate 3457 cnt (fun b => zdec (k0 + b)) (fun b => - zdec (kinv - b)).
proof.
move=> H0 H1 H2 Ek Hc b Hb /=.
have Sz : size (take cnt (drop k0 zdl)) = cnt.
+ by rewrite size_take 1:/# size_drop // size_zdl; smt().
have := mchk_sound _ _ b Hc _; first by rewrite Sz.
rewrite nth_rev; first by rewrite Sz.
have N1 : nth 0 (take cnt (drop k0 zdl)) b = zdec (k0 + b).
+ by rewrite nth_take 1,2:/# nth_drop 1,2:/#.
have N2 : nth 0 (take cnt (drop k0 zdl)) (cnt - (b + 1)) = zdec (kinv - b).
+ by rewrite nth_take 1,2:/# nth_drop 1,2:/# /zdec; congr; smt().
rewrite Sz N1 N2 => H.
have -> : zdec (k0 + b) * - zdec (kinv - b) = (- (zdec (k0 + b) * zdec (kinv - b) + 1)) + 1 by ring.
by rewrite -modzDml (neg0 _ _ H).
qed.

lemma mc3 : mchk (take 144 (drop 144 zdl)) (rev (take 144 (drop 144 zdl))) by rewrite /zdl /=.
lemma mc6 : mchk (take 72 (drop 72 zdl)) (rev (take 72 (drop 72 zdl))) by rewrite /zdl /=.
lemma mc12 : mchk (take 36 (drop 36 zdl)) (rev (take 36 (drop 36 zdl))) by rewrite /zdl /=.
lemma mc24 : mchk (take 18 (drop 18 zdl)) (rev (take 18 (drop 18 zdl))) by rewrite /zdl /=.

lemma ucert3 : unit_stage_certificate 3457 144 (fun b => zdec (144 + b)) (fun b => - zdec (287 - b)).
proof. by apply (ucert_of 144 287 144) => //; exact mc3. qed.
lemma ucert6 : unit_stage_certificate 3457 72 (fun b => zdec (72 + b)) (fun b => - zdec (143 - b)).
proof. by apply (ucert_of 72 143 72) => //; exact mc6. qed.
lemma ucert12 : unit_stage_certificate 3457 36 (fun b => zdec (36 + b)) (fun b => - zdec (71 - b)).
proof. by apply (ucert_of 36 71 36) => //; exact mc12. qed.
lemma ucert24 : unit_stage_certificate 3457 18 (fun b => zdec (18 + b)) (fun b => - zdec (35 - b)).
proof. by apply (ucert_of 18 35 18) => //; exact mc24. qed.

lemma tcert48 (b : int) : 0 <= b < 6 =>
  (zdec (17 - 2 * b - 1) * 2734 * 2734 * zdec (6 + 2 * b) - 1) %% 3457 = 0 /\
  (zdec (17 - 2 * b) * 2734 * zdec (6 + 2 * b + 1) - 1) %% 3457 = 0.
proof.
move=> Hb.
case (b = 0) => [->|?]; first by rewrite /zdec /zdl.
case (b = 1) => [->|?]; first by rewrite /zdec /zdl.
case (b = 2) => [->|?]; first by rewrite /zdec /zdl.
case (b = 3) => [->|?]; first by rewrite /zdec /zdl.
case (b = 4) => [->|?]; first by rewrite /zdec /zdl.
have -> : b = 5 by smt().
by rewrite /zdec /zdl.
qed.

lemma tcert144 (b : int) : 0 <= b < 2 =>
  (zdec (5 - 2 * b - 1) * 2734 * 2734 * zdec (2 + 2 * b) - 1) %% 3457 = 0 /\
  (zdec (5 - 2 * b) * 2734 * zdec (2 + 2 * b + 1) - 1) %% 3457 = 0.
proof.
move=> Hb.
case (b = 0) => [->|?]; first by rewrite /zdec /zdl.
have -> : b = 1 by smt().
by rewrite /zdec /zdl.
qed.

lemma zdec1 : zdec 1 = 2735 by rewrite /zdec /zdl.
