(* M21 H2 adapter: the seven inverse layer relations of the H2 translation,
   composed over H2Inv.full and carried to the extracted _poly_invntt. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2InverseView PolynomialBlock MixedInverse Radix2ButterflyAlgebra.
require import H2Arithmetic H2Common H2ForwardStage1 H2ForwardRadix3 H2InverseRadix2 H2InverseRadix3 H2InverseFinal.
require import H2InvR2_3 H2InvR2_6 H2InvR2_12 H2InvR2_24 H2InvR3_48 H2InvR3_144.
import Ring.IntID IntOrder.

op finall (A R : BArray1728.t) = forall k, 0 <= k < 432 => fin_ok A R k.

op inv7 (A B1 B2 B3 B4 B5 B6 R : BArray1728.t) =
  ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\ ilay2 B3 B4 24 35 18 /\
  ilay3 B4 B5 48 17 6 /\ ilay3 B5 B6 144 5 2 /\ finall B6 R.

lemma ilay3_bnd (A R : BArray1728.t) (s k0 cnt : int) : 0 < s => 3 * s * cnt = 864 => ilay3 A R s k0 cnt => in_q R.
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

lemma ilay2_bnd (A R : BArray1728.t) (s k0 cnt : int) : 0 < s => 2 * s * cnt = 864 => ilay2 A R s k0 cnt => in_q R.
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

lemma ir2h_3 (A : BArray1728.t) : hoare [H2Inv.ir2layer :
  rp = A /\ in_q A /\ step = W64.of_int 3 /\ k = W64.of_int 287 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 143 /\ ilay2 A res.`1 3 287 144].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (ir2layer_3_functional A H).
by proc; exfalso; smt().
qed.

lemma ir2h_6 (A : BArray1728.t) : hoare [H2Inv.ir2layer :
  rp = A /\ in_q A /\ step = W64.of_int 6 /\ k = W64.of_int 143 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 71 /\ ilay2 A res.`1 6 143 72].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (ir2layer_6_functional A H).
by proc; exfalso; smt().
qed.

lemma ir2h_12 (A : BArray1728.t) : hoare [H2Inv.ir2layer :
  rp = A /\ in_q A /\ step = W64.of_int 12 /\ k = W64.of_int 71 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 35 /\ ilay2 A res.`1 12 71 36].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (ir2layer_12_functional A H).
by proc; exfalso; smt().
qed.

lemma ir2h_24 (A : BArray1728.t) : hoare [H2Inv.ir2layer :
  rp = A /\ in_q A /\ step = W64.of_int 24 /\ k = W64.of_int 35 /\ zetasp = ztable ==>
  res.`2 = W64.of_int 17 /\ ilay2 A res.`1 24 35 18].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (ir2layer_24_functional A H).
by proc; exfalso; smt().
qed.

lemma ir3h_48 (A : BArray1728.t) : hoare [H2Inv.ir3layer :
  rp = A /\ in_q A /\ step = W64.of_int 48 /\ k = W64.of_int 17 ==>
  res.`2 = W64.of_int 5 /\ res.`3 = ztable /\ ilay3 A res.`1 48 17 6].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (ir3layer_48_functional A H).
by proc; exfalso; smt().
qed.

lemma ir3h_144 (A : BArray1728.t) : hoare [H2Inv.ir3layer :
  rp = A /\ in_q A /\ step = W64.of_int 144 /\ k = W64.of_int 5 ==>
  res.`2 = W64.of_int 1 /\ res.`3 = ztable /\ ilay3 A res.`1 144 5 2].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (ir3layer_144_functional A H).
by proc; exfalso; smt().
qed.

lemma finh (A : BArray1728.t) : hoare [H2Inv.ifinal : rp = A /\ in_q A ==> finall A res].
proof.
have [H|H] : in_q A \/ !in_q A by smt().
+ by conseq (final_functional A H).
by proc; exfalso; smt().
qed.

lemma inv_layers (A : BArray1728.t) : in_q A =>
  hoare [H2Inv.full : rp = A ==> exists B1 B2 B3 B4 B5 B6, inv7 A B1 B2 B3 B4 B5 B6 res].
proof.
move=> Hin; proc.
seq 2 : (rp = A /\ zs = ztable /\ k = W64.of_int 287); first by auto => />; rewrite ztable_eq.
seq 1 : (zs = ztable /\ k = W64.of_int 143 /\ ilay2 A rp 3 287 144).
+ by call (ir2h_3 A); auto => />.
exlim rp => B1.
seq 1 : (zs = ztable /\ k = W64.of_int 71 /\ ilay2 A B1 3 287 144 /\ ilay2 B1 rp 6 143 72).
+ call (ir2h_6 B1); auto => /> &hr H1.
  by apply (ilay2_bnd A B1 3 287 144).
exlim rp => B2.
seq 1 : (zs = ztable /\ k = W64.of_int 35 /\ ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 rp 12 71 36).
+ call (ir2h_12 B2); auto => /> &hr H1 H2.
  by apply (ilay2_bnd B1 B2 6 143 72).
exlim rp => B3.
seq 1 : (k = W64.of_int 17 /\ ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\
         ilay2 B3 rp 24 35 18).
+ call (ir2h_24 B3); auto => /> &hr H1 H2 H3.
  by apply (ilay2_bnd B2 B3 12 71 36).
exlim rp => B4.
seq 1 : (k = W64.of_int 5 /\ ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\
         ilay2 B3 B4 24 35 18 /\ ilay3 B4 rp 48 17 6).
+ call (ir3h_48 B4); auto => /> &hr H1 H2 H3 H4.
  by apply (ilay2_bnd B3 B4 24 35 18).
exlim rp => B5.
seq 1 : (ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\
         ilay2 B3 B4 24 35 18 /\ ilay3 B4 B5 48 17 6 /\ ilay3 B5 rp 144 5 2).
+ call (ir3h_144 B5); auto => /> &hr H1 H2 H3 H4 H5.
  by apply (ilay3_bnd B4 B5 48 17 6).
exlim rp => B6.
call (finh B6); auto => /> H1 H2 H3 H4 H5 H6.
split; first by apply (ilay3_bnd B5 B6 144 5 2).
move=> _ r HR.
by exists B1 B2 B3 B4 B5 B6.
qed.

