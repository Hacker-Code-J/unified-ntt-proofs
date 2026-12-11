(* M21 H2 amendment 1: inverse theorems on the unrolled _poly_invntt (context_u). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2InverseView H2Arithmetic H2Common H2ForwardStage1 H2InverseRadix2 H2InverseRadix3.
require import H2InverseFinal H2InverseFull H2InversePolynomial.
require import H2UCommon H2UInvR2_3 H2UInvR2_6 H2UInvR2_12 H2UInvR2_24 H2UInvR3_48 H2UInvR3_144.
import Ring.IntID IntOrder.

module H2InvU = {
  proc full(rp : BArray1728.t) : BArray1728.t = {
    rp <@ H2Target.M._inv_r2_layer_3(rp);
    rp <@ H2Target.M._inv_r2_layer_6(rp);
    rp <@ H2Target.M._inv_r2_layer_12(rp);
    rp <@ H2Target.M._inv_r2_layer_24(rp);
    rp <@ H2Target.M._inv_r3_layer_48(rp);
    rp <@ H2Target.M._inv_r3_layer_144(rp);
    rp <@ H2Inv.ifinal(rp);
    return rp;
  }
}.

lemma u_inverse_equiv : equiv [H2Target.M._poly_invntt ~ H2InvU.full : ={rp} ==> ={res}].
proof.
proc.
outline {1} [7 .. 8] by { rp <@ H2Inv.ifinal(rp); }.
sim.
qed.

lemma u_inverse_layers (A : BArray1728.t) : in_q A =>
  hoare [H2InvU.full : rp = A ==> exists B1 B2 B3 B4 B5 B6, inv7 A B1 B2 B3 B4 B5 B6 res].
proof.
move=> Hin; proc.
seq 1 : (ilay2 A rp 3 287 144).
+ by call (inv_r2_layer_3_functional A Hin); auto.
exlim rp => B1.
seq 1 : (ilay2 A B1 3 287 144 /\ ilay2 B1 rp 6 143 72).
+ have [Hb|Hb] : in_q B1 \/ !in_q B1 by smt().
  - by call (inv_r2_layer_6_functional B1 Hb); auto.
  exfalso => &hr [#] E F0.
  apply Hb; rewrite E.
  by apply (ilay2_bnd A rp{hr} 3 287 144).
exlim rp => B2.
seq 1 : (ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 rp 12 71 36).
+ have [Hb|Hb] : in_q B2 \/ !in_q B2 by smt().
  - by call (inv_r2_layer_12_functional B2 Hb); auto.
  exfalso => &hr [#] E F0 F1.
  apply Hb; rewrite E.
  by apply (ilay2_bnd B1 rp{hr} 6 143 72).
exlim rp => B3.
seq 1 : (ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\ ilay2 B3 rp 24 35 18).
+ have [Hb|Hb] : in_q B3 \/ !in_q B3 by smt().
  - by call (inv_r2_layer_24_functional B3 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2.
  apply Hb; rewrite E.
  by apply (ilay2_bnd B2 rp{hr} 12 71 36).
exlim rp => B4.
seq 1 : (ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\ ilay2 B3 B4 24 35 18 /\ ilay3 B4 rp 48 17 6).
+ have [Hb|Hb] : in_q B4 \/ !in_q B4 by smt().
  - by call (inv_r3_layer_48_functional B4 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3.
  apply Hb; rewrite E.
  by apply (ilay2_bnd B3 rp{hr} 24 35 18).
exlim rp => B5.
seq 1 : (ilay2 A B1 3 287 144 /\ ilay2 B1 B2 6 143 72 /\ ilay2 B2 B3 12 71 36 /\ ilay2 B3 B4 24 35 18 /\ ilay3 B4 B5 48 17 6 /\ ilay3 B5 rp 144 5 2).
+ have [Hb|Hb] : in_q B5 \/ !in_q B5 by smt().
  - by call (inv_r3_layer_144_functional B5 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3 F4.
  apply Hb; rewrite E.
  by apply (ilay3_bnd B4 rp{hr} 48 17 6).
exlim rp => B6.
have [Hb|Hb] : in_q B6 \/ !in_q B6 by smt().
+ call (finh B6); skip => &hr [#] E F0 F1 F2 F3 F4 F5.
  split; first by split; [rewrite E | exact Hb].
  move: F5; rewrite -E => F5.
  by move=> _ r Hr; exists B1 B2 B3 B4 B5 B6.

exfalso => &hr [#] E F0 F1 F2 F3 F4 F5.
apply Hb; rewrite E.
by apply (ilay3_bnd B5 rp{hr} 144 5 2).
qed.

lemma u_view_inverse (A : BArray1728.t) (coeff : int -> int) :
  in_q A => input_residues A coeff =>
  hoare [H2InvU.full : rp = A ==> coefficient_result coeff res].
proof.
move=> HA Hres.
conseq (u_inverse_layers A HA) => // &hr _ r [B1 B2 B3 B4 B5 B6 H].
exact (inv7_polynomial A B1 B2 B3 B4 B5 B6 r coeff H Hres).
qed.

lemma source_inverse_polynomial_u (A : BArray1728.t) (coeff : int -> int) :
  in_q A => input_residues A coeff =>
  hoare [H2Target.M._poly_invntt : rp = A ==> coefficient_result coeff res].
proof.
move=> HA Hres.
conseq u_inverse_equiv (u_view_inverse A coeff HA Hres) => /> /#.
qed.
