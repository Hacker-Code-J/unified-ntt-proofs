(* M22 H3 (port of M21 H2 amendment-1 composition): forward theorem on the unrolled _poly_ntt (context_u). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3ForwardView H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3ForwardRadix2 H3ForwardFull.
require import H3UCommon H3UFwdR3_192 H3UFwdR3_64 H3UFwdR2_32 H3UFwdR2_16 H3UFwdR2_8 H3UFwdR2_4.
import Ring.IntID IntOrder.

module H3FwdU = {
  proc full(rp : BArray2304.t) : BArray2304.t = {
    var k : W64.t;
    var zs : BArray576.t;
    (rp, k, zs) <@ H3Fwd.stage1(rp);
    rp <@ H3Target.M._fwd_r3_layer_192(rp);
    rp <@ H3Target.M._fwd_r3_layer_64(rp);
    rp <@ H3Target.M._fwd_r2_layer_32(rp);
    rp <@ H3Target.M._fwd_r2_layer_16(rp);
    rp <@ H3Target.M._fwd_r2_layer_8(rp);
    rp <@ H3Target.M._fwd_r2_layer_4(rp);
    return rp;
  }
}.

lemma u_forward_equiv : equiv [H3Target.M._poly_ntt ~ H3FwdU.full : ={rp} ==> ={res}].
proof.
proc.
outline {1} [1 .. 7] by { (rp, k, zetasp) <@ H3Fwd.stage1(rp); }.
sim.
qed.

lemma u_forward_layers (A : BArray2304.t) : in_q A =>
  hoare [H3FwdU.full : rp = A ==> exists B1 B2 B3 B4 B5 B6, fwd7 A B1 B2 B3 B4 B5 B6 res].
proof.
move=> Hin; proc.
seq 1 : (s1all A rp).
+ by call (stage1_functional A Hin); auto => /> /#.
exlim rp => B1.
seq 1 : (s1all A B1 /\ lay3 B1 rp 192 2 2).
+ have [Hb|Hb] : bnd B1 \/ !bnd B1 by smt().
  - by call (fwd_r3_layer_192_functional B1 Hb); auto.
  exfalso => &hr [#] E F0.
  apply Hb; rewrite E.
  exact (s1_bnd A rp{hr} F0).
exlim rp => B2.
seq 1 : (s1all A B1 /\ lay3 B1 B2 192 2 2 /\ lay3 B2 rp 64 6 6).
+ have [Hb|Hb] : bnd B2 \/ !bnd B2 by smt().
  - by call (fwd_r3_layer_64_functional B2 Hb); auto.
  exfalso => &hr [#] E F0 F1.
  apply Hb; rewrite E.
  by apply (lay3_bnd B1 rp{hr} 192 2 2).
exlim rp => B3.
seq 1 : (s1all A B1 /\ lay3 B1 B2 192 2 2 /\ lay3 B2 B3 64 6 6 /\ lay2 B3 rp 32 18 18).
+ have [Hb|Hb] : bnd B3 \/ !bnd B3 by smt().
  - by call (fwd_r2_layer_32_functional B3 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2.
  apply Hb; rewrite E.
  by apply (lay3_bnd B2 rp{hr} 64 6 6).
exlim rp => B4.
seq 1 : (s1all A B1 /\ lay3 B1 B2 192 2 2 /\ lay3 B2 B3 64 6 6 /\ lay2 B3 B4 32 18 18 /\ lay2 B4 rp 16 36 36).
+ have [Hb|Hb] : bnd B4 \/ !bnd B4 by smt().
  - by call (fwd_r2_layer_16_functional B4 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3.
  apply Hb; rewrite E.
  by apply (lay2_bnd B3 rp{hr} 32 18 18).
exlim rp => B5.
seq 1 : (s1all A B1 /\ lay3 B1 B2 192 2 2 /\ lay3 B2 B3 64 6 6 /\ lay2 B3 B4 32 18 18 /\ lay2 B4 B5 16 36 36 /\ lay2 B5 rp 8 72 72).
+ have [Hb|Hb] : bnd B5 \/ !bnd B5 by smt().
  - by call (fwd_r2_layer_8_functional B5 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3 F4.
  apply Hb; rewrite E.
  by apply (lay2_bnd B4 rp{hr} 16 36 36).
exlim rp => B6.
seq 1 : (s1all A B1 /\ lay3 B1 B2 192 2 2 /\ lay3 B2 B3 64 6 6 /\ lay2 B3 B4 32 18 18 /\ lay2 B4 B5 16 36 36 /\ lay2 B5 B6 8 72 72 /\ lay2 B6 rp 4 144 144).
+ have [Hb|Hb] : bnd B6 \/ !bnd B6 by smt().
  - by call (fwd_r2_layer_4_functional B6 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3 F4 F5.
  apply Hb; rewrite E.
  by apply (lay2_bnd B5 rp{hr} 8 72 72).
skip => &hr [#] F0 F1 F2 F3 F4 F5 F6.
by exists B1 B2 B3 B4 B5 B6.
qed.

lemma u_view_forward (A : BArray2304.t) : in_q A =>
  hoare [H3FwdU.full : rp = A ==> fwd_post A res /\ bnd res].
proof.
move=> Hin.
conseq (u_forward_layers A Hin) => // &hr _ r [B1 B2 B3 B4 B5 B6 H].
split; first by move=> k q Hk Hq; apply (forward_chain A B1 B2 B3 B4 B5 B6 r).
by have [_ [_ [_ [_ [_ [L5 L6]]]]]] := H; apply (lay2_bnd B6 r 4 144 144).
qed.

lemma source_forward_u (A : BArray2304.t) : in_q A =>
  hoare [H3Target.M._poly_ntt : rp = A ==> fwd_post A res /\ bnd res].
proof.
move=> Hin.
conseq u_forward_equiv (u_view_forward A Hin) => /> /#.
qed.
