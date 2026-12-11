(* M22 H3 (port of M21 H2 amendment-1 composition): inverse theorems on the unrolled _poly_invntt (context_u). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3InverseView H3Arithmetic H3Common H3ForwardStage1 H3InverseRadix2 H3InverseRadix3.
require import H3InverseFinal H3InverseFull H3InversePolynomial.
require import H3UCommon H3UInvR2_4 H3UInvR2_8 H3UInvR2_16 H3UInvR2_32 H3UInvR3_64 H3UInvR3_192.
import Ring.IntID IntOrder.

module H3InvU = {
  proc full(rp : BArray2304.t) : BArray2304.t = {
    rp <@ H3Target.M._inv_r2_layer_4(rp);
    rp <@ H3Target.M._inv_r2_layer_8(rp);
    rp <@ H3Target.M._inv_r2_layer_16(rp);
    rp <@ H3Target.M._inv_r2_layer_32(rp);
    rp <@ H3Target.M._inv_r3_layer_64(rp);
    rp <@ H3Target.M._inv_r3_layer_192(rp);
    rp <@ H3Inv.ifinal(rp);
    return rp;
  }
}.

lemma u_inverse_equiv : equiv [H3Target.M._poly_invntt ~ H3InvU.full : ={rp} ==> ={res}].
proof.
proc.
outline {1} [7 .. 8] by { rp <@ H3Inv.ifinal(rp); }.
sim.
qed.

lemma u_inverse_layers (A : BArray2304.t) : in_q A =>
  hoare [H3InvU.full : rp = A ==> exists B1 B2 B3 B4 B5 B6, inv7 A B1 B2 B3 B4 B5 B6 res].
proof.
move=> Hin; proc.
seq 1 : (ilay2 A rp 4 287 144).
+ by call (inv_r2_layer_4_functional A Hin); auto.
exlim rp => B1.
seq 1 : (ilay2 A B1 4 287 144 /\ ilay2 B1 rp 8 143 72).
+ have [Hb|Hb] : in_q B1 \/ !in_q B1 by smt().
  - by call (inv_r2_layer_8_functional B1 Hb); auto.
  exfalso => &hr [#] E F0.
  apply Hb; rewrite E.
  by apply (ilay2_bnd A rp{hr} 4 287 144).
exlim rp => B2.
seq 1 : (ilay2 A B1 4 287 144 /\ ilay2 B1 B2 8 143 72 /\ ilay2 B2 rp 16 71 36).
+ have [Hb|Hb] : in_q B2 \/ !in_q B2 by smt().
  - by call (inv_r2_layer_16_functional B2 Hb); auto.
  exfalso => &hr [#] E F0 F1.
  apply Hb; rewrite E.
  by apply (ilay2_bnd B1 rp{hr} 8 143 72).
exlim rp => B3.
seq 1 : (ilay2 A B1 4 287 144 /\ ilay2 B1 B2 8 143 72 /\ ilay2 B2 B3 16 71 36 /\ ilay2 B3 rp 32 35 18).
+ have [Hb|Hb] : in_q B3 \/ !in_q B3 by smt().
  - by call (inv_r2_layer_32_functional B3 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2.
  apply Hb; rewrite E.
  by apply (ilay2_bnd B2 rp{hr} 16 71 36).
exlim rp => B4.
seq 1 : (ilay2 A B1 4 287 144 /\ ilay2 B1 B2 8 143 72 /\ ilay2 B2 B3 16 71 36 /\ ilay2 B3 B4 32 35 18 /\ ilay3 B4 rp 64 17 6).
+ have [Hb|Hb] : in_q B4 \/ !in_q B4 by smt().
  - by call (inv_r3_layer_64_functional B4 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3.
  apply Hb; rewrite E.
  by apply (ilay2_bnd B3 rp{hr} 32 35 18).
exlim rp => B5.
seq 1 : (ilay2 A B1 4 287 144 /\ ilay2 B1 B2 8 143 72 /\ ilay2 B2 B3 16 71 36 /\ ilay2 B3 B4 32 35 18 /\ ilay3 B4 B5 64 17 6 /\ ilay3 B5 rp 192 5 2).
+ have [Hb|Hb] : in_q B5 \/ !in_q B5 by smt().
  - by call (inv_r3_layer_192_functional B5 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3 F4.
  apply Hb; rewrite E.
  by apply (ilay3_bnd B4 rp{hr} 64 17 6).
exlim rp => B6.
have [Hb|Hb] : in_q B6 \/ !in_q B6 by smt().
+ call (finh B6); skip => &hr [#] E F0 F1 F2 F3 F4 F5.
  split; first by split; [rewrite E | exact Hb].
  move: F5; rewrite -E => F5.
  by move=> _ r Hr; exists B1 B2 B3 B4 B5 B6.

exfalso => &hr [#] E F0 F1 F2 F3 F4 F5.
apply Hb; rewrite E.
by apply (ilay3_bnd B5 rp{hr} 192 5 2).
qed.

lemma u_view_inverse (A : BArray2304.t) (coeff : int -> int) :
  in_q A => input_residues A coeff =>
  hoare [H3InvU.full : rp = A ==> coefficient_result coeff res].
proof.
move=> HA Hres.
conseq (u_inverse_layers A HA) => // &hr _ r [B1 B2 B3 B4 B5 B6 H].
exact (inv7_polynomial A B1 B2 B3 B4 B5 B6 r coeff H Hres).
qed.

lemma source_inverse_polynomial_u (A : BArray2304.t) (coeff : int -> int) :
  in_q A => input_residues A coeff =>
  hoare [H3Target.M._poly_invntt : rp = A ==> coefficient_result coeff res].
proof.
move=> HA Hres.
conseq u_inverse_equiv (u_view_inverse A coeff HA Hres) => /> /#.
qed.
