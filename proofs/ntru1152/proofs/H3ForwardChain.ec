(* M22 H3 (stride port of M21 H2) adapter: the seven forward layer relations compose to "output block k
   is the input modulo X^3 - leaf k" (stride-3 components at the leaf point). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray2304 PolynomialBlock StridedRemainder MixedInverse.
require import H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3ForwardRadix2 H3ForwardResidue.
require import H2LeafPoints H2LeafPaths H3ZdecBridge H3TableBridge.
import Ring.IntID IntOrder.

lemma omega_val : decode omega = 2734 by rewrite /decode /omega W16.of_sintK /W16.smod.

lemma sel2 (l : int -> int) (z b t : int) : (t = 0 \/ t = 1) =>
  (l (2 * b) - z) %% 3457 = 0 => (l (2 * b + 1) + z) %% 3457 = 0 =>
  (l (2 * b + t) - (if t = 0 then z else - z)) %% 3457 = 0.
proof. by case=> ->. qed.

lemma sel3 (l : int -> int) (b t : int) : 0 <= t < 3 =>
  (l (3 * b + t) - (if t = 0 then l (3 * b) else if t = 1 then l (3 * b + 1) else l (3 * b + 2))) %% 3457 = 0.
proof. by move=> Ht; case (t = 0) => [->|?]; [|case (t = 1) => [->|?]; [|have -> : t = 2 by smt()]]. qed.

lemma split2 (c : int) : c = 2 * (c %/ 2) + c %% 2 /\ (c %% 2 = 0 \/ c %% 2 = 1).
proof. smt(divz_eq modz_ge0 ltz_pmod). qed.

lemma split3 (c : int) : c = 3 * (c %/ 3) + c %% 3 /\ 0 <= c %% 3 < 3.
proof. smt(divz_eq modz_ge0 ltz_pmod). qed.

(* one radix-2 step at block size s: child index c, parent index c %/ 2 *)
lemma r2_step (A R : BArray2304.t) (s k0 cnt c g : int) (l : int -> int) :
  0 < s => s %% 4 = 0 => 2 * s * cnt = 1152 => 0 <= c < 2 * cnt => 0 <= k0 => k0 + cnt <= 288 =>
  lay2 A R s k0 cnt =>
  (forall b, 0 <= b < cnt => (l (2 * b) - zdec (k0 + b)) %% 3457 = 0 /\ (l (2 * b + 1) + zdec (k0 + b)) %% 3457 = 0) =>
  (g ^ (s %/ 4) - l c) %% 3457 = 0 =>
  forall r, 0 <= r < 4 =>
  component_eval (observe R) (s * c) (s %/ 4) 4 r g %% 3457 =
  component_eval (observe A) (2 * s * (c %/ 2)) (2 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hn Hc Hk0 Hk Hlay Hroot Hg r Hr.
have [Ec Et] := split2 c.
have Hb : 0 <= c %/ 2 < cnt by smt(divz_ge0 ltz_divLR).
have [R0 R1] := Hroot (c %/ 2) Hb.
have Dz := ztab_dec (k0 + c %/ 2) _; first smt().
move: R0 R1; rewrite -Dz => R0 R1.
have S := sel2 l (decode (ztab (k0 + c %/ 2))) (c %/ 2) (c %% 2) Et R0 R1.
rewrite -Ec in S.
have := r2_comp A R s k0 cnt (c %/ 2) (c %% 2) g (l c) r Hs Hs3 Hn Hb Et Hr Hlay S _.
+ exact Hg.
have Ei : 2 * s * (c %/ 2) + s * (c %% 2) = s * c.
+ by rewrite {3}Ec; ring.
by rewrite Ei.
qed.

lemma r3_step (A R : BArray2304.t) (s k0 cnt c g : int) (l : int -> int) :
  0 < s => s %% 4 = 0 => 3 * s * cnt = 1152 => 0 <= c < 3 * cnt => 0 <= k0 => k0 + 2 * cnt <= 288 =>
  lay3 A R s k0 cnt =>
  (forall b, 0 <= b < cnt => l (3 * b) = zdec (k0 + 2 * b) /\
     (l (3 * b + 1) - 2734 * zdec (k0 + 2 * b)) %% 3457 = 0 /\
     (l (3 * b + 2) - 2734 * 2734 * zdec (k0 + 2 * b)) %% 3457 = 0 /\
     (zdec (k0 + 2 * b + 1) - zdec (k0 + 2 * b) * zdec (k0 + 2 * b)) %% 3457 = 0) =>
  (g ^ (s %/ 4) - l c) %% 3457 = 0 =>
  forall r, 0 <= r < 4 =>
  component_eval (observe R) (s * c) (s %/ 4) 4 r g %% 3457 =
  component_eval (observe A) (3 * s * (c %/ 3)) (3 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hn Hc Hk0 Hk Hlay Hroot Hg r Hr.
have [Ec Et] := split3 c.
have Hb : 0 <= c %/ 3 < cnt by smt(divz_ge0 ltz_divLR).
have [E0 [E1 [E2 EZ]]] := Hroot (c %/ 3) Hb.
have D0 := ztab_dec (k0 + 2 * (c %/ 3)) _; first smt().
have D1 := ztab_dec (k0 + 2 * (c %/ 3) + 1) _; first smt().
have := r3_comp A R s k0 cnt (c %/ 3) (c %% 3) g r
  (l (3 * (c %/ 3))) (l (3 * (c %/ 3) + 1)) (l (3 * (c %/ 3) + 2)) Hs Hs3 Hn Hb Et Hr Hlay _ _ _ _ _ _.
+ by rewrite omega_val.
+ by rewrite D0 D1.
+ by rewrite D0 E0.
+ by rewrite omega_val D0.
+ by rewrite omega_val D0.
+ have S := sel3 l (c %/ 3) (c %% 3) Et.
  rewrite -Ec in S.
  pose v := (if c %% 3 = 0 then l (3 * (c %/ 3)) else if c %% 3 = 1 then l (3 * (c %/ 3) + 1) else l (3 * (c %/ 3) + 2)).
  have -> : g ^ (s %/ 4) - v = (g ^ (s %/ 4) - l c) + (l c - v) by ring.
  by apply add0.
have Ei : 3 * s * (c %/ 3) + s * (c %% 3) = s * c.
+ by rewrite {3}Ec; ring.
by rewrite Ei.
qed.
