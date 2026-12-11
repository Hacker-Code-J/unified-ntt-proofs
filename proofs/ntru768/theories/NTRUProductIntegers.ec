(* M20 R3b: pure integer facts for the NTRU+768 product (kept apart from the
   W16/array layer so that no cloned ring notation is in scope).
   Reused unchanged: M11 initial_path certificate. *)
require import AllCore IntDiv Ring StdBigop.
require import PolynomialBlock MixedInverse NTRUMixedResiduePoints.
require NTRUMixedRootPathsInitial.
import Ring.IntID Bigint.

lemma big4 (f : int -> int) : BIA.bigi predT f 0 4 = f 0 + f 1 + f 2 + f 3.
proof. by rewrite (BIA.big_int_recr 3) // (BIA.big_int_recr 2) // (BIA.big_int_recr 1) // BIA.big_int1. qed.

lemma leaf_trinomial (k : int) : 0 <= k < 192 =>
  (leaf_point k ^ 192 - leaf_point k ^ 96 + 1) %% 3457 = 0.
proof.
move=> Hk.
have P := NTRUMixedRootPathsInitial.initial_path k Hk.
have -> : leaf_point k ^ 192 = leaf_point k ^ 96 * leaf_point k ^ 96 by rewrite -exprD_nneg.
pose x := leaf_point k ^ 96.
have Hx : x %% 3457 = (if k < 96 then 2735 else 1 - 2735) %% 3457.
+ by move: P; rewrite /initial_other_root /initial_root /x; case (k < 96).
have -> : x * x - x + 1 = x * x + (-1) * x + 1 by ring.
pose c := if k < 96 then 2735 else 1 - 2735.
have E : (x * x + (-1) * x + 1) %% 3457 = (c * c + (-1) * c + 1) %% 3457.
+ by do! (apply mod_add_eq || apply mod_mul_eq || assumption || done).
by rewrite E /c; case (k < 96).
qed.

lemma c0_congr (a0 a1 a2 a3 b0 b1 b2 b3 x0 x1 x2 x3 y0 y1 y2 y3 z q : int) :
  a0 %% q = x0 %% q => a1 %% q = x1 %% q => a2 %% q = x2 %% q => a3 %% q = x3 %% q =>
  b0 %% q = y0 %% q => b1 %% q = y1 %% q => b2 %% q = y2 %% q => b3 %% q = y3 %% q =>
  (a0 * b0 + z * (a1 * b3 + a2 * b2 + a3 * b1)) %% q = (x0 * y0 + z * (x1 * y3 + x2 * y2 + x3 * y1)) %% q /\
  (a0 * b1 + a1 * b0 + z * (a2 * b3 + a3 * b2)) %% q = (x0 * y1 + x1 * y0 + z * (x2 * y3 + x3 * y2)) %% q /\
  (a0 * b2 + a1 * b1 + a2 * b0 + z * (a3 * b3)) %% q = (x0 * y2 + x1 * y1 + x2 * y0 + z * (x3 * y3)) %% q /\
  (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) %% q = (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) %% q.
proof. by move=> *; do! (split || apply mod_add_eq || apply mod_mul_eq || assumption || done). qed.


lemma shape0 (a0 a1 a2 a3 b0 b1 b2 b3 g : int) :
  a0 * b0 + g * (a1 * b3 + a2 * b2 + a3 * b1) = a0 * b0 + g * a1 * b3 + g * a2 * b2 + g * a3 * b1.
proof. by ring. qed.

lemma shape1 (a0 a1 a2 a3 b0 b1 b2 b3 g : int) :
  a0 * b1 + a1 * b0 + g * (a2 * b3 + a3 * b2) = a0 * b1 + a1 * b0 + g * a2 * b3 + g * a3 * b2.
proof. by ring. qed.

lemma shape2 (a0 a1 a2 a3 b0 b1 b2 b3 g : int) :
  a0 * b2 + a1 * b1 + a2 * b0 + g * (a3 * b3) = a0 * b2 + a1 * b1 + a2 * b0 + g * a3 * b3.
proof. by ring. qed.
