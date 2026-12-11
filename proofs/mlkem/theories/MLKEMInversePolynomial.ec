(* M20 R2: ML-KEM ref inverse polynomial endpoint on the original extracted
   _poly_invntt and on the r2_invntt export. Input pairs are the residues of an
   integer polynomial a modulo X^2 - gamma_k (parity form); output is R*a.
   Frozen core used unchanged: ScaledInverseAlgebra, Radix2ButterflyAlgebra,
   PolynomialBlock; core extension used: NegacyclicParity (ev/od). *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray256 BArray512 R2Target PolynomialBlock Radix2ButterflyAlgebra ScaledInverseAlgebra.
require import NegacyclicParity MLKEMInverseArithmetic MLKEMInverseLayer MLKEMInverseFull.
require MLKEMLayer MLKEMVirtualForward MLKEMResiduePoints.
require MLKEMInverseRootBridge0.
require MLKEMInverseRootBridge1.
require MLKEMInverseRootBridge2.
require MLKEMInverseRootBridge3.
require MLKEMInverseRootBridge4.
require MLKEMInverseRootBridge5.
require MLKEMInverseRootBridge6.
import Ring.IntID.

op input_residues (ap : BArray512.t) (coeff : int -> int) =
  forall k, 0 <= k < 128 =>
    observe ap (2 * k) %% 3329 = eval (ev coeff) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329 /\
    observe ap (2 * k + 1) %% 3329 = eval (od coeff) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329.

op coefficient_result (coeff : int -> int) (out : BArray512.t) =
  final_bound out /\
  forall i, 0 <= i < 256 => observe out i %% 3329 = (65536 * coeff i) %% 3329.

lemma stage0_integer (a b : BArray512.t) :
  Shared.stage a b 2 64 (roots 0) =>
  inverse_stage 3329 1 2 64 (roots 0) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert0 : unit_stage_certificate 3329 64 (MLKEMLayer.roots 63) (roots 0).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge0.stage0_reciprocal b Hb). qed.

lemma stage1_integer (a b : BArray512.t) :
  Shared.stage a b 4 32 (roots 64) =>
  inverse_stage 3329 1 4 32 (roots 64) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert1 : unit_stage_certificate 3329 32 (MLKEMLayer.roots 31) (roots 64).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge1.stage1_reciprocal b Hb). qed.

lemma stage2_integer (a b : BArray512.t) :
  Shared.stage a b 8 16 (roots 96) =>
  inverse_stage 3329 1 8 16 (roots 96) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert2 : unit_stage_certificate 3329 16 (MLKEMLayer.roots 15) (roots 96).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge2.stage2_reciprocal b Hb). qed.

lemma stage3_integer (a b : BArray512.t) :
  Shared.stage a b 16 8 (roots 112) =>
  inverse_stage 3329 1 16 8 (roots 112) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert3 : unit_stage_certificate 3329 8 (MLKEMLayer.roots 7) (roots 112).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge3.stage3_reciprocal b Hb). qed.

lemma stage4_integer (a b : BArray512.t) :
  Shared.stage a b 32 4 (roots 120) =>
  inverse_stage 3329 1 32 4 (roots 120) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert4 : unit_stage_certificate 3329 4 (MLKEMLayer.roots 3) (roots 120).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge4.stage4_reciprocal b Hb). qed.

lemma stage5_integer (a b : BArray512.t) :
  Shared.stage a b 64 2 (roots 124) =>
  inverse_stage 3329 1 64 2 (roots 124) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert5 : unit_stage_certificate 3329 2 (MLKEMLayer.roots 1) (roots 124).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge5.stage5_reciprocal b Hb). qed.

lemma stage6_integer (a b : BArray512.t) :
  Shared.stage a b 128 1 (roots 126) =>
  inverse_stage 3329 1 128 1 (roots 126) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert6 : unit_stage_certificate 3329 1 (MLKEMLayer.roots 0) (roots 126).
proof. by move=> b Hb; rewrite (MLKEMInverseRootBridge6.stage6_reciprocal b Hb). qed.

lemma inverse_trace_scaled (ap out : BArray512.t) (trace : BArray512.t list) (coeff : int -> int) :
  full_relation ap trace out =>
  eqmod 3329 (MLKEMVirtualForward.forward coeff) (observe ap) 256 =>
  eqmod 3329 (scale 128 (MLKEMVirtualForward.state0 coeff)) (observe (nth witness trace 7)) 256.
proof.
move=> [Hs [Hfirst [S0 [S1 [S2 [S3 [S4 [S5 [S6 [Hbound Hnorm]]]]]]]]]] Hinitial.
have H0 : eqmod 3329 (scale 1 (MLKEMVirtualForward.state7 coeff)) (observe (nth witness trace 0)) 256.
+ by rewrite scale_one Hfirst; exact Hinitial.
have H1 : eqmod 3329 (scale 2 (MLKEMVirtualForward.state6 coeff))
    (observe (nth witness trace 1)) 256.
+ exact (scaled_stage_cancel 3329 1 2 64
    (MLKEMLayer.roots 63) (roots 0)
    (MLKEMVirtualForward.state6 coeff) (MLKEMVirtualForward.state7 coeff)
    (observe (nth witness trace 0)) (observe (nth witness trace 1))
    _ cert0 (MLKEMVirtualForward.stage6_integer coeff)
    (stage0_integer _ _ S0) H0); done.
have H2 : eqmod 3329 (scale 4 (MLKEMVirtualForward.state5 coeff))
    (observe (nth witness trace 2)) 256.
+ exact (scaled_stage_cancel 3329 2 4 32
    (MLKEMLayer.roots 31) (roots 64)
    (MLKEMVirtualForward.state5 coeff) (MLKEMVirtualForward.state6 coeff)
    (observe (nth witness trace 1)) (observe (nth witness trace 2))
    _ cert1 (MLKEMVirtualForward.stage5_integer coeff)
    (stage1_integer _ _ S1) H1); done.
have H3 : eqmod 3329 (scale 8 (MLKEMVirtualForward.state4 coeff))
    (observe (nth witness trace 3)) 256.
+ exact (scaled_stage_cancel 3329 4 8 16
    (MLKEMLayer.roots 15) (roots 96)
    (MLKEMVirtualForward.state4 coeff) (MLKEMVirtualForward.state5 coeff)
    (observe (nth witness trace 2)) (observe (nth witness trace 3))
    _ cert2 (MLKEMVirtualForward.stage4_integer coeff)
    (stage2_integer _ _ S2) H2); done.
have H4 : eqmod 3329 (scale 16 (MLKEMVirtualForward.state3 coeff))
    (observe (nth witness trace 4)) 256.
+ exact (scaled_stage_cancel 3329 8 16 8
    (MLKEMLayer.roots 7) (roots 112)
    (MLKEMVirtualForward.state3 coeff) (MLKEMVirtualForward.state4 coeff)
    (observe (nth witness trace 3)) (observe (nth witness trace 4))
    _ cert3 (MLKEMVirtualForward.stage3_integer coeff)
    (stage3_integer _ _ S3) H3); done.
have H5 : eqmod 3329 (scale 32 (MLKEMVirtualForward.state2 coeff))
    (observe (nth witness trace 5)) 256.
+ exact (scaled_stage_cancel 3329 16 32 4
    (MLKEMLayer.roots 3) (roots 120)
    (MLKEMVirtualForward.state2 coeff) (MLKEMVirtualForward.state3 coeff)
    (observe (nth witness trace 4)) (observe (nth witness trace 5))
    _ cert4 (MLKEMVirtualForward.stage2_integer coeff)
    (stage4_integer _ _ S4) H4); done.
have H6 : eqmod 3329 (scale 64 (MLKEMVirtualForward.state1 coeff))
    (observe (nth witness trace 6)) 256.
+ exact (scaled_stage_cancel 3329 32 64 2
    (MLKEMLayer.roots 1) (roots 124)
    (MLKEMVirtualForward.state1 coeff) (MLKEMVirtualForward.state2 coeff)
    (observe (nth witness trace 5)) (observe (nth witness trace 6))
    _ cert5 (MLKEMVirtualForward.stage1_integer coeff)
    (stage5_integer _ _ S5) H5); done.
have H7 : eqmod 3329 (scale 128 (MLKEMVirtualForward.state0 coeff))
    (observe (nth witness trace 7)) 256.
+ exact (scaled_stage_cancel 3329 64 128 1
    (MLKEMLayer.roots 0) (roots 126)
    (MLKEMVirtualForward.state0 coeff) (MLKEMVirtualForward.state1 coeff)
    (observe (nth witness trace 6)) (observe (nth witness trace 7))
    _ cert6 (MLKEMVirtualForward.stage0_integer coeff)
    (stage6_integer _ _ S6) H6); done.
exact H7.
qed.

lemma residues_forward (ap : BArray512.t) (coeff : int -> int) :
  input_residues ap coeff => eqmod 3329 (MLKEMVirtualForward.forward coeff) (observe ap) 256.
proof.
move=> H i Hi.
have Ei := divz_eq i 2.
have Hk : 0 <= i %/ 2 < 128 by smt().
have [He Ho] := H (i %/ 2) Hk.
case (i %% 2 = 0) => Hp.
+ have -> : i = 2 * (i %/ 2) by smt().
  rewrite He /MLKEMVirtualForward.forward.
  by rewrite -(MLKEMVirtualForward.parity_residue_ev coeff (i %/ 2) Hk) /ev.
have -> : i = 2 * (i %/ 2) + 1 by smt(modz_ge0 ltz_pmod).
rewrite Ho /MLKEMVirtualForward.forward.
by rewrite -(MLKEMVirtualForward.parity_residue_od coeff (i %/ 2) Hk) /od.
qed.

lemma full_relation_polynomial (ap out : BArray512.t) (trace : BArray512.t list) (coeff : int -> int) :
  full_relation ap trace out => input_residues ap coeff => coefficient_result coeff out.
proof.
move=> Hfull Hres.
have Hinitial := residues_forward ap coeff Hres.
have Hraw := inverse_trace_scaled ap out trace coeff Hfull Hinitial.
have Hcoeff : eqmod 3329 (scale 128 coeff) (observe (nth witness trace 7)) 256.
+ move=> i Hi.
  by move: (Hraw i Hi); rewrite /scale /MLKEMVirtualForward.state0 modzMmr.
have [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hbound Hnorm]]]]]]]]]] := Hfull.
have Hn : eqmod 3329 (scale 512 (observe (nth witness trace 7))) (observe out) 256.
+ move=> i Hi; rewrite /scale (mulrC 512).
  by rewrite (Hnorm i Hi).
have H := scaled_normalization 3329 256 128 512 65536 coeff
  (observe (nth witness trace 7)) (observe out) _ Hcoeff Hn; first done.
split; first exact Hbound.
by move=> i Hi; rewrite -(H i Hi).
qed.

lemma actual_inverse_polynomial_total (ap : BArray512.t) (coeff : int -> int) :
  input_bound ap => input_residues ap coeff =>
  phoare [R2Target.M._poly_invntt : rp = ap ==> coefficient_result coeff res] = 1%r.
proof.
move=> Hinput Hres.
conseq (_ : _ ==> exists trace, full_relation ap trace res : >= 1%r).
+ move=> &hr Harg result [trace Ht].
  exact (full_relation_polynomial ap result trace coeff Ht Hres).
by conseq (actual_inverse_total ap Hinput).
qed.

lemma export_inverse_polynomial_total (ap : BArray512.t) (coeff : int -> int) :
  input_bound ap => input_residues ap coeff =>
  phoare [R2Target.M.r2_invntt : rp = ap ==> coefficient_result coeff res] = 1%r.
proof.
move=> Hinput Hres.
proc.
call (actual_inverse_polynomial_total ap coeff Hinput Hres).
by auto.
qed.
