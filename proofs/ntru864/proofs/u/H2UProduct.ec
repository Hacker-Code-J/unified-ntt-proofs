(* M21 H2 amendment 1: NTRU+864 NTT product theorem over the unrolled extracted
   _poly_ntt, _poly_basemul, _poly_invntt. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray1728 H2Target H2Common H2ForwardStage1 H2ForwardRadix3 H2ForwardFull H2Basemul H2InversePolynomial.
require import TrinomialResidue3 H2ProductCore H2UForward H2UInverse.

module H2ProdU = {
  proc mul(a : BArray1728.t, b : BArray1728.t, r : BArray1728.t) : BArray1728.t = {
    var fa, fb, c : BArray1728.t;
    fa <@ H2Target.M._poly_ntt(a);
    fb <@ H2Target.M._poly_ntt(b);
    c <@ H2Target.M._poly_basemul(r, fa, fb);
    r <@ H2Target.M._poly_invntt(c);
    return r;
  }
}.

lemma product_hoare_u (A B : BArray1728.t) : in_q A => in_q B =>
  hoare [H2ProdU.mul : a = A /\ b = B ==> product_post A B res].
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
