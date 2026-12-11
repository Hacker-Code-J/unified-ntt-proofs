(* M22 H3 (port of M21 H2 amendment-1 composition): NTRU+1152 NTT product theorem over the unrolled extracted
   _poly_ntt, _poly_basemul, _poly_invntt. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray2304 H3Target H3Common H3ForwardStage1 H3ForwardRadix3 H3ForwardFull H3Basemul H3InversePolynomial.
require import TrinomialResidue1152 H3ProductCore H3UForward H3UInverse.

module H3ProdU = {
  proc mul(a : BArray2304.t, b : BArray2304.t, r : BArray2304.t) : BArray2304.t = {
    var fa, fb, c : BArray2304.t;
    fa <@ H3Target.M._poly_ntt(a);
    fb <@ H3Target.M._poly_ntt(b);
    c <@ H3Target.M._poly_basemul(r, fa, fb);
    r <@ H3Target.M._poly_invntt(c);
    return r;
  }
}.

lemma product_hoare_u (A B : BArray2304.t) : in_q A => in_q B =>
  hoare [H3ProdU.mul : a = A /\ b = B ==> product_post A B res].
proof.
move=> HA HB.
proc.
seq 1 : (b = B /\ fwd_post A fa /\ bnd fa).
+ by call (source_forward_u A HA); auto.
seq 1 : (fwd_post A fa /\ bnd fa /\ fwd_post B fb /\ bnd fb).
+ by call (source_forward_u B HB); auto => />.
exlim fa, fb => FA FB.
seq 1 : (fwd_post A FA /\ fwd_post B FB /\ bmall FA FB c 288).
+ have [Hb|Hb] : (bnd FA /\ bnd FB) \/ !(bnd FA /\ bnd FB) by smt().
  - have [Ha Hb'] := Hb.
    by call (basemul_functional FA FB Ha Hb'); auto => />.
  by exfalso; smt().
exlim c => C.
have [H|H] : (fwd_post A FA /\ fwd_post B FB /\ bmall FA FB C 288) \/ !(fwd_post A FA /\ fwd_post B FB /\ bmall FA FB C 288) by smt().
+ have [H1 [H2 H3]] := H.
  have [Hq Hres] := basemul_residues A B FA FB C H1 H2 H3.
  by call (source_inverse_polynomial_u C (tconv (observe A) (observe B)) Hq Hres); auto => />.
by exfalso; smt().
qed.
