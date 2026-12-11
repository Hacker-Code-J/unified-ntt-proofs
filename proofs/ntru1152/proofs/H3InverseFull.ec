(* M22 H3: layer-independent part of the inverse composition (stride port of M21 H2InverseFull). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3InverseView PolynomialBlock MixedInverse Radix2ButterflyAlgebra.
require import H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3InverseRadix2 H3InverseRadix3 H3InverseFinal.
import Ring.IntID IntOrder.

op finall (A R : BArray2304.t) = forall k, 0 <= k < 576 => fin_ok A R k.

op inv7 (A B1 B2 B3 B4 B5 B6 R : BArray2304.t) =
  ilay2 A B1 4 287 144 /\ ilay2 B1 B2 8 143 72 /\ ilay2 B2 B3 16 71 36 /\ ilay2 B3 B4 32 35 18 /\
  ilay3 B4 B5 64 17 6 /\ ilay3 B5 B6 192 5 2 /\ finall B6 R.



lemma ilay3_bnd (A R : BArray2304.t) (s k0 cnt : int) : 0 < s => 3 * s * cnt = 1152 => ilay3 A R s k0 cnt => in_q R.
proof.
move=> Hs Hn H j Hj.
have H3 : 0 < 3 * s by smt().
have Ej : j = j %/ (3 * s) * (3 * s) + j %% (3 * s) by apply divz_eq.
have Hb : 0 <= j %/ (3 * s) < cnt.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hu : 0 <= j %% (3 * s) < 3 * s by smt(modz_ge0 ltz_pmod).
have Eu : j %% (3 * s) = j %% (3 * s) %/ s * s + j %% (3 * s) %% s by apply divz_eq.
have Ht : 0 <= j %% (3 * s) %/ s < 3.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hi : 0 <= j %% (3 * s) %% s < s by smt(modz_ge0 ltz_pmod).
have := H (j %/ (3 * s)) (j %% (3 * s) %% s) Hb Hi; rewrite /ir3ok => [#] L0 U0 L1 U1 L2 U2 _.
case (j %% (3 * s) %/ s = 0) => T0.
+ by rewrite Ej Eu T0 /= (_ : j %/ (3 * s) * (3 * s) = 3 * s * (j %/ (3 * s))) 1:#ring; smt().
case (j %% (3 * s) %/ s = 1) => T1.
+ by rewrite Ej Eu T1 /= (_ : j %/ (3 * s) * (3 * s) + (s + j %% (3 * s) %% s) =
     3 * s * (j %/ (3 * s)) + j %% (3 * s) %% s + s) 1:#ring; smt().
have T2 : j %% (3 * s) %/ s = 2 by smt().
by rewrite Ej Eu T2 /= (_ : j %/ (3 * s) * (3 * s) + (2 * s + j %% (3 * s) %% s) =
     3 * s * (j %/ (3 * s)) + j %% (3 * s) %% s + 2 * s) 1:#ring; smt().
qed.

lemma ilay2_bnd (A R : BArray2304.t) (s k0 cnt : int) : 0 < s => 2 * s * cnt = 1152 => ilay2 A R s k0 cnt => in_q R.
proof.
move=> Hs Hn H j Hj.
have H2 : 0 < 2 * s by smt().
have Ej : j = j %/ (2 * s) * (2 * s) + j %% (2 * s) by apply divz_eq.
have Hb : 0 <= j %/ (2 * s) < cnt.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hu : 0 <= j %% (2 * s) < 2 * s by smt(modz_ge0 ltz_pmod).
case (j %% (2 * s) < s) => Hlt.
+ have := H (j %/ (2 * s)) (j %% (2 * s)) Hb _; first smt().
  rewrite /ir2ok => [#] L0 U0 _.
  by rewrite Ej (_ : j %/ (2 * s) * (2 * s) = 2 * s * (j %/ (2 * s))) 1:#ring; smt().
have := H (j %/ (2 * s)) (j %% (2 * s) - s) Hb _; first smt().
rewrite /ir2ok => [#] _ _ L1 U1 _.
by rewrite Ej (_ : j %/ (2 * s) * (2 * s) + j %% (2 * s) = 2 * s * (j %/ (2 * s)) + (j %% (2 * s) - s) + s) 1:#ring; smt().
qed.

lemma finh (A : BArray2304.t) : hoare [H3Inv.ifinal : rp = A /\ in_q A ==> finall A res].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (final_functional A H).
by proc; exfalso; smt().
qed.
