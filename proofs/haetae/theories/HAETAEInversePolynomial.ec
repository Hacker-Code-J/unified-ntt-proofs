(* M20 R1: HAETAE inverse polynomial bridge and endpoint on the original
   extracted _poly_invntt and the original export poly_invntt_jazz.
   Frozen core used unchanged: ScaledInverseAlgebra, Radix2ButterflyAlgebra,
   PolynomialBlock. No source-execution axiom is introduced. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HpolyProductTarget PolynomialBlock Radix2ButterflyAlgebra ScaledInverseAlgebra.
require import HAETAEInverseArithmetic HAETAEInverseLayer HAETAEInverseInstances HAETAEInverseFull.
require HAETAELayer HAETAEVirtualForward HAETAEEvaluationPoints.
require HAETAEInverseRootBridge0.
require HAETAEInverseRootBridge1.
require HAETAEInverseRootBridge2.
require HAETAEInverseRootBridge3.
require HAETAEInverseRootBridge4.
require HAETAEInverseRootBridge5.
require HAETAEInverseRootBridge6.
require HAETAEInverseRootBridge7.
import Ring.IntID.

op input_evaluations (ap : BArray1024.t) (coeff : int -> int) =
  forall i, 0 <= i < 256 => observe ap i %% 64513 =
    eval coeff 0 256 (HAETAEEvaluationPoints.evaluation_point i) %% 64513.

op coefficient_result (coeff : int -> int) (out : BArray1024.t) =
  HAETAEInverseFull.output_bound out /\
  forall i, 0 <= i < 256 => observe out i %% 64513 = (4294967296 * coeff i) %% 64513.

lemma stage0_integer (a b : BArray1024.t) :
  Layer0.Shared.stage a b 1 128 (roots 0) =>
  inverse_stage 64513 1 1 128 (roots 0) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert0 : unit_stage_certificate 64513 128
    (HAETAELayer.roots 127) (roots 0).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge0.stage0_reciprocal b Hb). qed.

lemma stage1_integer (a b : BArray1024.t) :
  Layer1.Shared.stage a b 2 64 (roots 128) =>
  inverse_stage 64513 1 2 64 (roots 128) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert1 : unit_stage_certificate 64513 64
    (HAETAELayer.roots 63) (roots 128).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge1.stage1_reciprocal b Hb). qed.

lemma stage2_integer (a b : BArray1024.t) :
  Layer2.Shared.stage a b 4 32 (roots 192) =>
  inverse_stage 64513 1 4 32 (roots 192) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert2 : unit_stage_certificate 64513 32
    (HAETAELayer.roots 31) (roots 192).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge2.stage2_reciprocal b Hb). qed.

lemma stage3_integer (a b : BArray1024.t) :
  Layer3.Shared.stage a b 8 16 (roots 224) =>
  inverse_stage 64513 1 8 16 (roots 224) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert3 : unit_stage_certificate 64513 16
    (HAETAELayer.roots 15) (roots 224).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge3.stage3_reciprocal b Hb). qed.

lemma stage4_integer (a b : BArray1024.t) :
  Layer4.Shared.stage a b 16 8 (roots 240) =>
  inverse_stage 64513 1 16 8 (roots 240) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert4 : unit_stage_certificate 64513 8
    (HAETAELayer.roots 7) (roots 240).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge4.stage4_reciprocal b Hb). qed.

lemma stage5_integer (a b : BArray1024.t) :
  Layer5.Shared.stage a b 32 4 (roots 248) =>
  inverse_stage 64513 1 32 4 (roots 248) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert5 : unit_stage_certificate 64513 4
    (HAETAELayer.roots 3) (roots 248).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge5.stage5_reciprocal b Hb). qed.

lemma stage6_integer (a b : BArray1024.t) :
  Layer6.Shared.stage a b 64 2 (roots 252) =>
  inverse_stage 64513 1 64 2 (roots 252) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert6 : unit_stage_certificate 64513 2
    (HAETAELayer.roots 1) (roots 252).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge6.stage6_reciprocal b Hb). qed.

lemma stage7_integer (a b : BArray1024.t) :
  Layer7.Shared.stage a b 128 1 (roots 254) =>
  inverse_stage 64513 1 128 1 (roots 254) (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
move: Hl Hr; rewrite /q => Hl Hr.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma cert7 : unit_stage_certificate 64513 1
    (HAETAELayer.roots 0) (roots 254).
proof. by move=> b Hb; rewrite (HAETAEInverseRootBridge7.stage7_reciprocal b Hb). qed.

lemma inverse_trace_scaled (ap out : BArray1024.t) (trace : BArray1024.t list) (coeff : int -> int) :
  full_relation ap trace out =>
  eqmod 64513 (HAETAEVirtualForward.forward coeff) (observe ap) 256 =>
  eqmod 64513 (scale 256 (HAETAEVirtualForward.state0 coeff)) (observe (nth witness trace 8)) 256.
proof.
move=> [Hs [Hfirst [S0 [S1 [S2 [S3 [S4 [S5 [S6 [S7 [Hbound Hnorm]]]]]]]]]]] Hinitial.
have H0 : eqmod 64513 (scale 1 (HAETAEVirtualForward.state8 coeff)) (observe (nth witness trace 0)) 256.
+ by rewrite scale_one Hfirst; exact Hinitial.
have H1 : eqmod 64513 (scale 2 (HAETAEVirtualForward.state7 coeff))
    (observe (nth witness trace 1)) 256.
+ exact (scaled_stage_cancel 64513 1 1 128
    (HAETAELayer.roots 127) (roots 0)
    (HAETAEVirtualForward.state7 coeff) (HAETAEVirtualForward.state8 coeff)
    (observe (nth witness trace 0)) (observe (nth witness trace 1))
    _ cert0 (HAETAEVirtualForward.stage7_integer coeff)
    (stage0_integer _ _ S0) H0); done.
have H2 : eqmod 64513 (scale 4 (HAETAEVirtualForward.state6 coeff))
    (observe (nth witness trace 2)) 256.
+ exact (scaled_stage_cancel 64513 2 2 64
    (HAETAELayer.roots 63) (roots 128)
    (HAETAEVirtualForward.state6 coeff) (HAETAEVirtualForward.state7 coeff)
    (observe (nth witness trace 1)) (observe (nth witness trace 2))
    _ cert1 (HAETAEVirtualForward.stage6_integer coeff)
    (stage1_integer _ _ S1) H1); done.
have H3 : eqmod 64513 (scale 8 (HAETAEVirtualForward.state5 coeff))
    (observe (nth witness trace 3)) 256.
+ exact (scaled_stage_cancel 64513 4 4 32
    (HAETAELayer.roots 31) (roots 192)
    (HAETAEVirtualForward.state5 coeff) (HAETAEVirtualForward.state6 coeff)
    (observe (nth witness trace 2)) (observe (nth witness trace 3))
    _ cert2 (HAETAEVirtualForward.stage5_integer coeff)
    (stage2_integer _ _ S2) H2); done.
have H4 : eqmod 64513 (scale 16 (HAETAEVirtualForward.state4 coeff))
    (observe (nth witness trace 4)) 256.
+ exact (scaled_stage_cancel 64513 8 8 16
    (HAETAELayer.roots 15) (roots 224)
    (HAETAEVirtualForward.state4 coeff) (HAETAEVirtualForward.state5 coeff)
    (observe (nth witness trace 3)) (observe (nth witness trace 4))
    _ cert3 (HAETAEVirtualForward.stage4_integer coeff)
    (stage3_integer _ _ S3) H3); done.
have H5 : eqmod 64513 (scale 32 (HAETAEVirtualForward.state3 coeff))
    (observe (nth witness trace 5)) 256.
+ exact (scaled_stage_cancel 64513 16 16 8
    (HAETAELayer.roots 7) (roots 240)
    (HAETAEVirtualForward.state3 coeff) (HAETAEVirtualForward.state4 coeff)
    (observe (nth witness trace 4)) (observe (nth witness trace 5))
    _ cert4 (HAETAEVirtualForward.stage3_integer coeff)
    (stage4_integer _ _ S4) H4); done.
have H6 : eqmod 64513 (scale 64 (HAETAEVirtualForward.state2 coeff))
    (observe (nth witness trace 6)) 256.
+ exact (scaled_stage_cancel 64513 32 32 4
    (HAETAELayer.roots 3) (roots 248)
    (HAETAEVirtualForward.state2 coeff) (HAETAEVirtualForward.state3 coeff)
    (observe (nth witness trace 5)) (observe (nth witness trace 6))
    _ cert5 (HAETAEVirtualForward.stage2_integer coeff)
    (stage5_integer _ _ S5) H5); done.
have H7 : eqmod 64513 (scale 128 (HAETAEVirtualForward.state1 coeff))
    (observe (nth witness trace 7)) 256.
+ exact (scaled_stage_cancel 64513 64 64 2
    (HAETAELayer.roots 1) (roots 252)
    (HAETAEVirtualForward.state1 coeff) (HAETAEVirtualForward.state2 coeff)
    (observe (nth witness trace 6)) (observe (nth witness trace 7))
    _ cert6 (HAETAEVirtualForward.stage1_integer coeff)
    (stage6_integer _ _ S6) H6); done.
have H8 : eqmod 64513 (scale 256 (HAETAEVirtualForward.state0 coeff))
    (observe (nth witness trace 8)) 256.
+ exact (scaled_stage_cancel 64513 128 128 1
    (HAETAELayer.roots 0) (roots 254)
    (HAETAEVirtualForward.state0 coeff) (HAETAEVirtualForward.state1 coeff)
    (observe (nth witness trace 7)) (observe (nth witness trace 8))
    _ cert7 (HAETAEVirtualForward.stage0_integer coeff)
    (stage7_integer _ _ S7) H7); done.
exact H8.
qed.

lemma full_relation_polynomial (ap out : BArray1024.t) (trace : BArray1024.t list) (coeff : int -> int) :
  full_relation ap trace out => input_evaluations ap coeff => coefficient_result coeff out.
proof.
move=> Hfull Heval.
have Hinitial : eqmod 64513 (HAETAEVirtualForward.forward coeff) (observe ap) 256.
+ move=> i Hi.
  by rewrite (HAETAEVirtualForward.forward_evaluation coeff i Hi) -(Heval i Hi).
have Hraw := inverse_trace_scaled ap out trace coeff Hfull Hinitial.
have Hcoeff : eqmod 64513 (scale 256 coeff) (observe (nth witness trace 8)) 256.
+ move=> i Hi.
  by move: (Hraw i Hi); rewrite /scale /HAETAEVirtualForward.state0 modzMmr.
have [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hbound Hnorm]]]]]]]]]]] := Hfull.
have Hn : eqmod 64513 (scale 3836 (observe (nth witness trace 8))) (observe out) 256.
+ move=> i Hi; rewrite /scale (mulrC 3836).
  by move: (Hnorm i Hi); rewrite /q => ->.
have H := scaled_normalization 64513 256 256 3836 4294967296 coeff
  (observe (nth witness trace 8)) (observe out) _ Hcoeff Hn; first done.
split; first exact Hbound.
by move=> i Hi; rewrite -(H i Hi).
qed.

lemma actual_inverse_polynomial_total (ap : BArray1024.t) (coeff : int -> int) :
  input_bound ap => input_evaluations ap coeff =>
  phoare [HpolyProductTarget.M._poly_invntt : rp = ap ==> coefficient_result coeff res] = 1%r.
proof.
move=> Hinput Heval.
conseq (_ : _ ==> exists trace, full_relation ap trace res : >= 1%r).
+ move=> &hr Harg result [trace Ht].
  exact (full_relation_polynomial ap result trace coeff Ht Heval).
by conseq (actual_inverse_total ap Hinput).
qed.

lemma export_inverse_polynomial_total (ap : BArray1024.t) (coeff : int -> int) :
  input_bound ap => input_evaluations ap coeff =>
  phoare [HpolyProductTarget.M.poly_invntt_jazz : rp = ap ==> coefficient_result coeff res] = 1%r.
proof.
move=> Hinput Heval.
proc.
call (actual_inverse_polynomial_total ap coeff Hinput Heval).
by auto => />; rewrite /protect_ptr.
qed.
