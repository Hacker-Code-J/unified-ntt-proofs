(* M22 H3 (stride port of M21 H2) adapter: forward NTT of the H2 translation as stride-3 remainders.
   Each layer relation (sfwd / tfwd / forward_pair, as proved on the actual
   procedures) is turned into one step of the frozen StridedRemainder
   component evaluation, with the generated leaf paths and table bridges. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray2304 PolynomialBlock StridedRemainder MixedInverse Radix2ButterflyAlgebra.
require import H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3ForwardRadix2 H2TernaryEval.
import Ring.IntID IntOrder.

lemma congr_root (x y r1 r2 : int) : (r1 - r2) %% 3457 = 0 =>
  (x + r1 * y) %% 3457 = (x + r2 * y) %% 3457.
proof.
move=> H; apply back.
have -> : x + r1 * y - (x + r2 * y) = y * (r1 - r2) by ring.
by apply mul0.
qed.

lemma r2_comp (A R : BArray2304.t) (s k0 cnt b t g rt : int) (r : int) :
  0 < s => s %% 4 = 0 => 2 * s * cnt = 1152 => 0 <= b < cnt => (t = 0 \/ t = 1) => 0 <= r < 4 =>
  lay2 A R s k0 cnt =>
  (rt - (if t = 0 then decode (ztab (k0 + b)) else - decode (ztab (k0 + b)))) %% 3457 = 0 =>
  (g ^ (s %/ 4) - rt) %% 3457 = 0 =>
  component_eval (observe R) (2 * s * b + s * t) (s %/ 4) 4 r g %% 3457 =
  component_eval (observe A) (2 * s * b) (2 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hn Hb Ht Hr Hlay Hrt Hg.
have E3 : 4 * (s %/ 4) = s by smt(divz_eq).
apply (component_binary_evaluation (observe A) (observe R) (2 * s * b) (2 * s * b + s * t) (s %/ 4) 4 rt g r 3457).
+ smt(divz_ge0).
+ move=> i Hi.
  have Hp : 0 <= 4 * i + r < s by smt().
  have := Hlay b (4 * i + r) Hb Hp.
  rewrite /r2ok => [#] _ _ _ _ [Hu Hv].
  rewrite E3.
  case (t = 0) => T.
  - rewrite T /=.
    have -> : 2 * s * b + 4 * i + r = 2 * s * b + (4 * i + r) by ring.
    have -> : 2 * s * b + s + 4 * i + r = 2 * s * b + s + (4 * i + r) by ring.
    rewrite Hu; move: Hrt; rewrite T /= => Hrt.
    rewrite (congr_root _ _ rt (decode (ztab (k0 + b)))) //.
    by rewrite (_ : 2 * s * b + (4 * i + r) + s = 2 * s * b + s + (4 * i + r)) 1:#ring.
  have T1 : t = 1 by smt().
  rewrite T1 /=.
  have -> : 2 * s * b + s + 4 * i + r = 2 * s * b + (4 * i + r) + s by ring.
  have -> : 2 * s * b + 4 * i + r = 2 * s * b + (4 * i + r) by ring.
  rewrite Hv; move: Hrt; rewrite T1 /= => Hrt.
  rewrite (congr_root _ _ rt (- decode (ztab (k0 + b)))) //.
  have N : forall (x z y : int), x - z * y = x + (- z) * y by move=> x z y; ring.
  by rewrite N.
by apply back.
qed.

lemma r3_comp (A R : BArray2304.t) (s k0 cnt b t g r r0 r1 r2 : int) :
  0 < s => s %% 4 = 0 => 3 * s * cnt = 1152 => 0 <= b < cnt => 0 <= t < 3 => 0 <= r < 4 =>
  lay3 A R s k0 cnt =>
  (1 + decode omega + decode omega * decode omega) %% 3457 = 0 =>
  (decode (ztab (k0 + 2 * b + 1)) - decode (ztab (k0 + 2 * b)) * decode (ztab (k0 + 2 * b))) %% 3457 = 0 =>
  (r0 - decode (ztab (k0 + 2 * b))) %% 3457 = 0 =>
  (r1 - decode omega * decode (ztab (k0 + 2 * b))) %% 3457 = 0 =>
  (r2 - decode omega * decode omega * decode (ztab (k0 + 2 * b))) %% 3457 = 0 =>
  (g ^ (s %/ 4) - (if t = 0 then r0 else if t = 1 then r1 else r2)) %% 3457 = 0 =>
  component_eval (observe R) (3 * s * b + s * t) (s %/ 4) 4 r g %% 3457 =
  component_eval (observe A) (3 * s * b) (3 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hn Hb Ht Hr Hlay HW HZ H0 H1 H2 Hg.
have E3 : 4 * (s %/ 4) = s by smt(divz_eq).
apply (component_ternary_evaluation (observe A) (observe R) (3 * s * b) (3 * s * b + s * t) (s %/ 4) 4
  (if t = 0 then r0 else if t = 1 then r1 else r2) g r 3457).
+ smt(divz_ge0).
+ move=> i Hi.
  have Hp : 0 <= 4 * i + r < s by smt().
  have := Hlay b (4 * i + r) Hb Hp.
  rewrite /r3ok => [#] _ _ _ _ _ _ Hf.
  have [U0 [U1 U2]] := tfwd_eval _ _ _ _ _ _ _ _ _ _ r0 r1 r2 HW HZ H0 H1 H2 Hf.
  rewrite (_ : 2 * 4 * (s %/ 4) = 2 * s) 1:/# E3.
  have Ia : 3 * s * b + 4 * i + r = 3 * s * b + (4 * i + r) by ring.
  have Ib : 3 * s * b + s + 4 * i + r = 3 * s * b + (4 * i + r) + s by ring.
  have Ic : 3 * s * b + 2 * s + 4 * i + r = 3 * s * b + (4 * i + r) + 2 * s by ring.
  rewrite Ia Ib Ic.
  case (t = 0) => T0.
  - by rewrite T0 /= (_ : 3 * s * b + s * 0 + 4 * i + r = 3 * s * b + (4 * i + r)) 1:#ring U0.
  case (t = 1) => T1.
  - by rewrite T1 /= (_ : 3 * s * b + s * 1 + 4 * i + r = 3 * s * b + (4 * i + r) + s) 1:#ring U1.
  have T2 : t = 2 by smt().
  by rewrite T2 /= (_ : 3 * s * b + s * 2 + 4 * i + r = 3 * s * b + (4 * i + r) + 2 * s) 1:#ring U2.
by apply back.
qed.

lemma s1_comp (A R : BArray2304.t) (t g r rt : int) :
  (t = 0 \/ t = 1) => 0 <= r < 4 =>
  (forall k, 0 <= k < 576 => s1ok (ztab 1) A R k) =>
  (rt - (if t = 0 then decode (ztab 1) else 1 - decode (ztab 1))) %% 3457 = 0 =>
  (g ^ 144 - rt) %% 3457 = 0 =>
  component_eval (observe R) (576 * t) 144 4 r g %% 3457 =
  component_eval (observe A) 0 (2 * 144) 4 r g %% 3457.
proof.
move=> Ht Hr Hs Hrt Hg.
apply (component_binary_evaluation (observe A) (observe R) 0 (576 * t) 144 4 rt g r 3457) => //.
+ move=> i Hi.
  have := Hs (4 * i + r) _; first smt().
  rewrite /s1ok /sfwd => [#] _ _ _ _ Hu Hv.
  case (t = 0) => T.
  - move: Hrt; rewrite T /= => Hrt.
    rewrite (_ : 0 + 4 * i + r = 4 * i + r) 1:#ring (_ : 0 + 4 * 144 + 4 * i + r = 4 * i + r + 576) 1:#ring Hu.
    by rewrite (congr_root _ _ rt (decode (ztab 1))).
  have T1 : t = 1 by smt().
  move: Hrt; rewrite T1 /= => Hrt.
  rewrite (_ : 576 + 4 * i + r = 4 * i + r + 576) 1:#ring Hv.
  by rewrite (congr_root _ _ rt (1 - decode (ztab 1))).
by apply back.
qed.
