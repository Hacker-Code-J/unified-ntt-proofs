(* M21 H2 adapter (pure integer algebra): the radix-3 butterfly relation of the
   frozen MixedInverse.tfwd, under the cube-root certificate 1 + w + w^2 = 0 and
   z2 = z1^2, is evaluation of x0 + X x1 + X^2 x2 at the three child roots
   z1, w z1, w^2 z1 (each given up to congruence). *)
require import AllCore IntDiv Ring StdOrder.
require import MixedInverse.
import Ring.IntID IntOrder.

lemma tfwd_eval (q z1 z2 w x0 x1 x2 u0 u1 u2 r0 r1 r2 : int) :
  (1 + w + w * w) %% q = 0 => (z2 - z1 * z1) %% q = 0 =>
  (r0 - z1) %% q = 0 => (r1 - w * z1) %% q = 0 => (r2 - w * w * z1) %% q = 0 =>
  tfwd q z1 z2 w x0 x1 x2 u0 u1 u2 =>
  u0 %% q = (x0 + r0 * x1 + (r0 * r0) * x2) %% q /\
  u1 %% q = (x0 + r1 * x1 + (r1 * r1) * x2) %% q /\
  u2 %% q = (x0 + r2 * x1 + (r2 * r2) * x2) %% q.
proof.
move=> HW HZ H0 H1 H2 [F0 [F1 F2]].
have f0 := sub0 _ _ _ F0. have f1 := sub0 _ _ _ F1. have f2 := sub0 _ _ _ F2.
split.
+ apply back.
  have -> : u0 - (x0 + r0 * x1 + r0 * r0 * x2) =
    (u0 - (x0 + z1 * x1 + z2 * x2)) + (- x1) * (r0 - z1) + x2 * (z2 - z1 * z1) +
    (- x2 * (r0 + z1)) * (r0 - z1) by ring.
  apply add0; first apply add0; first apply add0.
  - exact f0.
  - exact (mul0 _ _ _ H0).
  - exact (mul0 _ _ _ HZ).
  exact (mul0 _ _ _ H0).
split.
+ apply back.
  have -> : u1 - (x0 + r1 * x1 + r1 * r1 * x2) =
    (u1 - (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2))) + (- x1) * (r1 - w * z1) +
    (- x2 * z2) * (1 + w + w * w) + (x2 * w * w) * (z2 - z1 * z1) +
    (- x2 * (r1 + w * z1)) * (r1 - w * z1) by ring.
  apply add0; first apply add0; first apply add0; first apply add0.
  - exact f1.
  - exact (mul0 _ _ _ H1).
  - exact (mul0 _ _ _ HW).
  - exact (mul0 _ _ _ HZ).
  exact (mul0 _ _ _ H1).
apply back.
have -> : u2 - (x0 + r2 * x1 + r2 * r2 * x2) =
  (u2 - (x0 - z1 * x1 - w * (z1 * x1 - z2 * x2))) + (- x1) * (r2 - w * w * z1) +
  (- x1 * z1) * (1 + w + w * w) + (x2 * w) * (z2 - z1 * z1) +
  (- x2 * w * z1 * z1 * (w - 1)) * (1 + w + w * w) +
  (- x2 * (r2 + w * w * z1)) * (r2 - w * w * z1) by ring.
apply add0; first apply add0; first apply add0; first apply add0; first apply add0.
- exact f2.
- exact (mul0 _ _ _ H2).
- exact (mul0 _ _ _ HW).
- exact (mul0 _ _ _ HZ).
- exact (mul0 _ _ _ HW).
exact (mul0 _ _ _ H2).
qed.
