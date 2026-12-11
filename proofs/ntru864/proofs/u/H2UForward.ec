(* M21 H2 amendment 1: forward theorem on the unrolled _poly_ntt (context_u). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2ForwardView H2Arithmetic H2Common H2ForwardStage1 H2ForwardRadix3 H2ForwardRadix2 H2ForwardFull.
require import H2UCommon H2UFwdR3_144 H2UFwdR3_48 H2UFwdR2_24 H2UFwdR2_12 H2UFwdR2_6 H2UFwdR2_3.
import Ring.IntID IntOrder.

module H2FwdU = {
  proc full(rp : BArray1728.t) : BArray1728.t = {
    var k : W64.t;
    var zs : BArray576.t;
    (rp, k, zs) <@ H2Fwd.stage1(rp);
    rp <@ H2Target.M._fwd_r3_layer_144(rp);
    rp <@ H2Target.M._fwd_r3_layer_48(rp);
    rp <@ H2Target.M._fwd_r2_layer_24(rp);
    rp <@ H2Target.M._fwd_r2_layer_12(rp);
    rp <@ H2Target.M._fwd_r2_layer_6(rp);
    rp <@ H2Target.M._fwd_r2_layer_3(rp);
    return rp;
  }
}.

lemma u_forward_equiv : equiv [H2Target.M._poly_ntt ~ H2FwdU.full : ={rp} ==> ={res}].
proof.
proc.
outline {1} [1 .. 7] by { (rp, k, zetasp) <@ H2Fwd.stage1(rp); }.
sim.
qed.

lemma u_forward_layers (A : BArray1728.t) : in_q A =>
  hoare [H2FwdU.full : rp = A ==> exists B1 B2 B3 B4 B5 B6, fwd7 A B1 B2 B3 B4 B5 B6 res].
proof.
move=> Hin; proc.
seq 1 : (s1all A rp).
+ by call (stage1_functional A Hin); auto => /> /#.
exlim rp => B1.
seq 1 : (s1all A B1 /\ lay3 B1 rp 144 2 2).
+ have [Hb|Hb] : bnd B1 \/ !bnd B1 by smt().
  - by call (fwd_r3_layer_144_functional B1 Hb); auto.
  exfalso => &hr [#] E F0.
  apply Hb; rewrite E.
  exact (s1_bnd A rp{hr} F0).
exlim rp => B2.
seq 1 : (s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 rp 48 6 6).
+ have [Hb|Hb] : bnd B2 \/ !bnd B2 by smt().
  - by call (fwd_r3_layer_48_functional B2 Hb); auto.
  exfalso => &hr [#] E F0 F1.
  apply Hb; rewrite E.
  by apply (lay3_bnd B1 rp{hr} 144 2 2).
exlim rp => B3.
seq 1 : (s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\ lay2 B3 rp 24 18 18).
+ have [Hb|Hb] : bnd B3 \/ !bnd B3 by smt().
  - by call (fwd_r2_layer_24_functional B3 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2.
  apply Hb; rewrite E.
  by apply (lay3_bnd B2 rp{hr} 48 6 6).
exlim rp => B4.
seq 1 : (s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\ lay2 B3 B4 24 18 18 /\ lay2 B4 rp 12 36 36).
+ have [Hb|Hb] : bnd B4 \/ !bnd B4 by smt().
  - by call (fwd_r2_layer_12_functional B4 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3.
  apply Hb; rewrite E.
  by apply (lay2_bnd B3 rp{hr} 24 18 18).
exlim rp => B5.
seq 1 : (s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\ lay2 B3 B4 24 18 18 /\ lay2 B4 B5 12 36 36 /\ lay2 B5 rp 6 72 72).
+ have [Hb|Hb] : bnd B5 \/ !bnd B5 by smt().
  - by call (fwd_r2_layer_6_functional B5 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3 F4.
  apply Hb; rewrite E.
  by apply (lay2_bnd B4 rp{hr} 12 36 36).
exlim rp => B6.
seq 1 : (s1all A B1 /\ lay3 B1 B2 144 2 2 /\ lay3 B2 B3 48 6 6 /\ lay2 B3 B4 24 18 18 /\ lay2 B4 B5 12 36 36 /\ lay2 B5 B6 6 72 72 /\ lay2 B6 rp 3 144 144).
+ have [Hb|Hb] : bnd B6 \/ !bnd B6 by smt().
  - by call (fwd_r2_layer_3_functional B6 Hb); auto.
  exfalso => &hr [#] E F0 F1 F2 F3 F4 F5.
  apply Hb; rewrite E.
  by apply (lay2_bnd B5 rp{hr} 6 72 72).
skip => &hr [#] F0 F1 F2 F3 F4 F5 F6.
by exists B1 B2 B3 B4 B5 B6.
qed.

lemma u_view_forward (A : BArray1728.t) : in_q A =>
  hoare [H2FwdU.full : rp = A ==> fwd_post A res /\ bnd res].
proof.
move=> Hin.
conseq (u_forward_layers A Hin) => // &hr _ r [B1 B2 B3 B4 B5 B6 H].
split; first by move=> k q Hk Hq; apply (forward_chain A B1 B2 B3 B4 B5 B6 r).
by have [_ [_ [_ [_ [_ [L5 L6]]]]]] := H; apply (lay2_bnd B6 r 3 144 144).
qed.

lemma source_forward_u (A : BArray1728.t) : in_q A =>
  hoare [H2Target.M._poly_ntt : rp = A ==> fwd_post A res /\ bnd res].
proof.
move=> Hin.
conseq u_forward_equiv (u_view_forward A Hin) => /> /#.
qed.
