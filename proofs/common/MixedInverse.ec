(* M20 core EXTENSION (new file; no frozen file is modified).
   Scaled cancellation for the two non-radix-2 stages of a mixed-radix NTT:
   - ternary_cancel: an unnormalised radix-3 inverse butterfly applied to an
     s-scaled forward radix-3 butterfly returns 3*s times the input, given the
     cube-root relation 1 + w + w^2 = 0 and two reciprocity certificates;
   - split_cancel: the inverse of an asymmetric two-factor split
     (x0 + r*x1, x0 + o*x1) with r + o = 1, scaled by N, returns 2*N*s times
     the input, given K*(r - o) = 1 and N2 = 2*N.
   All relations are congruences modulo q; the forward forms are exactly the
   ones computed by the NTRU+ reference code. No modulus or table is assumed. *)
require import AllCore IntDiv Ring StdOrder.
import Ring.IntID IntOrder.

lemma sub0 (a b q : int) : a %% q = b %% q => (a - b) %% q = 0.
proof. by move=> H; rewrite -modzDml H modzDml subrr. qed.

lemma add0 (a b q : int) : a %% q = 0 => b %% q = 0 => (a + b) %% q = 0.
proof. by move=> Ha Hb; rewrite -modzDml Ha -modzDmr Hb. qed.

lemma mul0 (a b q : int) : a %% q = 0 => (b * a) %% q = 0.
proof. by move=> H; rewrite -modzMmr H. qed.

lemma neg0 (a q : int) : a %% q = 0 => (- a) %% q = 0.
proof. by move=> H; rewrite -modzNm H. qed.

lemma back (a b q : int) : (a - b) %% q = 0 => a %% q = b %% q.
proof.
move=> H.
have -> : a = (a - b) + b by ring.
by rewrite -modzDml H.
qed.

op tfwd (q z1 z2 w x0 x1 x2 u0 u1 u2 : int) =
  u0 %% q = (x0 + z1 * x1 + z2 * x2) %% q /\
  u1 %% q = (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2)) %% q /\
  u2 %% q = (x0 - z1 * x1 - w * (z1 * x1 - z2 * x2)) %% q.

op tinv (q w y1 y2 c0 c1 c2 r0 r1 r2 : int) =
  r0 %% q = (c0 + c1 + c2) %% q /\
  r1 %% q = (y1 * (c2 - c0 + w * (c1 - c0))) %% q /\
  r2 %% q = (y2 * (c2 - c1 - w * (c1 - c0))) %% q.

lemma ternary_cancel (q z1 z2 w y1 y2 s x0 x1 x2 u0 u1 u2 c0 c1 c2 r0 r1 r2 : int) :
  (1 + w + w * w) %% q = 0 =>
  (y1 * w * w * z1 - 1) %% q = 0 =>
  (y2 * w * z2 - 1) %% q = 0 =>
  tfwd q z1 z2 w x0 x1 x2 u0 u1 u2 =>
  c0 %% q = (s * u0) %% q => c1 %% q = (s * u1) %% q => c2 %% q = (s * u2) %% q =>
  tinv q w y1 y2 c0 c1 c2 r0 r1 r2 =>
  r0 %% q = (3 * s * x0) %% q /\ r1 %% q = (3 * s * x1) %% q /\ r2 %% q = (3 * s * x2) %% q.
proof.
move=> HP HY1 HY2 [F0 [F1 F2]] E0 E1 E2 [D0 [D1 D2]].
have f0 := sub0 _ _ _ F0. have f1 := sub0 _ _ _ F1. have f2 := sub0 _ _ _ F2.
have e0 := sub0 _ _ _ E0. have e1 := sub0 _ _ _ E1. have e2 := sub0 _ _ _ E2.
have d0 := sub0 _ _ _ D0. have d1 := sub0 _ _ _ D1. have d2 := sub0 _ _ _ D2.
split.
+ apply back.
  have -> : r0 - 3 * s * x0 =
    (r0 - (c0 + c1 + c2)) + ((c0 - s * u0) + (c1 - s * u1) + (c2 - s * u2)) +
    s * ((u0 - (x0 + z1 * x1 + z2 * x2)) + (u1 - (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2))) +
         (u2 - (x0 - z1 * x1 - w * (z1 * x1 - z2 * x2)))) by ring.
  apply add0; first apply add0; first exact d0.
  - by apply add0; [apply add0; [exact e0 | exact e1] | exact e2].
  by apply mul0; apply add0; [apply add0; [exact f0 | exact f1] | exact f2].
split.
+ apply back.
  have -> : r1 - 3 * s * x1 =
    (r1 - y1 * (c2 - c0 + w * (c1 - c0))) +
    y1 * ((c2 - s * u2) - (c0 - s * u0) + w * ((c1 - s * u1) - (c0 - s * u0))) +
    y1 * s * ((u2 - (x0 - z1 * x1 - w * (z1 * x1 - z2 * x2))) -
              (u0 - (x0 + z1 * x1 + z2 * x2)) +
              w * ((u1 - (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2))) -
                   (u0 - (x0 + z1 * x1 + z2 * x2)))) +
    3 * s * x1 * (y1 * w * w * z1 - 1) +
    (- 2 * s * x1 * y1 * z1 - s * x2 * y1 * z2) * (1 + w + w * w) by ring.
  apply add0; first apply add0; first apply add0; first apply add0.
  - exact d1.
  - apply mul0; apply add0; first by apply add0; [exact e2 | apply neg0; exact e0].
    by apply mul0; apply add0; [exact e1 | apply neg0; exact e0].
  - apply mul0; apply add0; first by apply add0; [exact f2 | apply neg0; exact f0].
    by apply mul0; apply add0; [exact f1 | apply neg0; exact f0].
  - exact (mul0 _ _ _ HY1).
  exact (mul0 _ _ _ HP).
apply back.
have -> : r2 - 3 * s * x2 =
  (r2 - y2 * (c2 - c1 - w * (c1 - c0))) +
  y2 * ((c2 - s * u2) - (c1 - s * u1) - w * ((c1 - s * u1) - (c0 - s * u0))) +
  y2 * s * ((u2 - (x0 - z1 * x1 - w * (z1 * x1 - z2 * x2))) -
            (u1 - (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2))) -
            w * ((u1 - (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2))) -
                 (u0 - (x0 + z1 * x1 + z2 * x2)))) +
  3 * s * x2 * (y2 * w * z2 - 1) +
  (- s * x1 * y2 * z1 + s * x2 * y2 * z2) * (1 + w + w * w) by ring.
apply add0; first apply add0; first apply add0; first apply add0.
- exact d2.
- apply mul0; apply add0; first by apply add0; [exact e2 | apply neg0; exact e1].
  rewrite (_ : - w * ((c1 - s * u1) - (c0 - s * u0)) = (- w) * ((c1 - s * u1) - (c0 - s * u0))) 1:#ring.
  by apply mul0; apply add0; [exact e1 | apply neg0; exact e0].
- apply mul0; apply add0; first by apply add0; [exact f2 | apply neg0; exact f1].
  rewrite (_ : forall t, - w * t = (- w) * t) 1:/#.
  by apply mul0; apply add0; [exact f1 | apply neg0; exact f0].
- exact (mul0 _ _ _ HY2).
exact (mul0 _ _ _ HP).
qed.

op sfwd (q r o a0 a1 c0 c1 : int) =
  c0 %% q = (a0 + r * a1) %% q /\ c1 %% q = (a0 + o * a1) %% q.

lemma split_cancel (q r o kk nn n2 s a0 a1 c0 c1 d0 d1 t2 e0 e1 : int) :
  (r + o - 1) %% q = 0 => (kk * (r - o) - 1) %% q = 0 => (n2 - 2 * nn) %% q = 0 =>
  sfwd q r o a0 a1 c0 c1 =>
  d0 %% q = (s * c0) %% q => d1 %% q = (s * c1) %% q =>
  t2 %% q = (kk * (d0 - d1)) %% q =>
  e0 %% q = (nn * ((d0 + d1) - t2)) %% q =>
  e1 %% q = (n2 * t2) %% q =>
  e0 %% q = (2 * nn * s * a0) %% q /\ e1 %% q = (2 * nn * s * a1) %% q.
proof.
move=> HS HT HM [F0 F1] E0 E1 T2 O0 O1.
have f0 := sub0 _ _ _ F0. have f1 := sub0 _ _ _ F1.
have g0 := sub0 _ _ _ E0. have g1 := sub0 _ _ _ E1.
have t2' := sub0 _ _ _ T2. have o0 := sub0 _ _ _ O0. have o1 := sub0 _ _ _ O1.
split.
+ apply back.
  have -> : e0 - 2 * nn * s * a0 =
    (e0 - nn * ((d0 + d1) - t2)) + (- nn) * (t2 - kk * (d0 - d1)) +
    nn * (1 - kk) * (d0 - s * c0) + nn * (1 + kk) * (d1 - s * c1) +
    nn * s * (1 - kk) * (c0 - (a0 + r * a1)) + nn * s * (1 + kk) * (c1 - (a0 + o * a1)) +
    nn * s * a1 * (r + o - 1) + (- nn * s * a1) * (kk * (r - o) - 1) by ring.
  apply add0; first apply add0; first apply add0; first apply add0; first apply add0; first apply add0;
    first apply add0.
  - exact o0.
  - exact (mul0 _ _ _ t2').
  - exact (mul0 _ _ _ g0).
  - exact (mul0 _ _ _ g1).
  - exact (mul0 _ _ _ f0).
  - exact (mul0 _ _ _ f1).
  - exact (mul0 _ _ _ HS).
  exact (mul0 _ _ _ HT).
apply back.
have -> : e1 - 2 * nn * s * a1 =
  (e1 - n2 * t2) + n2 * (t2 - kk * (d0 - d1)) + n2 * kk * ((d0 - s * c0) - (d1 - s * c1)) +
  n2 * kk * s * ((c0 - (a0 + r * a1)) - (c1 - (a0 + o * a1))) +
  n2 * s * a1 * (kk * (r - o) - 1) + s * a1 * (n2 - 2 * nn) by ring.
apply add0; first apply add0; first apply add0; first apply add0; first apply add0.
- exact o1.
- by apply mul0; exact t2'.
- by apply mul0; apply add0; [exact g0 | apply neg0; exact g1].
- by apply mul0; apply add0; [exact f0 | apply neg0; exact f1].
- by apply mul0; exact HT.
by apply mul0; exact HM.
qed.
