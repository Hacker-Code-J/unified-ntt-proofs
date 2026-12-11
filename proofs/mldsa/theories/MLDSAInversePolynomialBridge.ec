(* Generated ML-DSA inverse polynomial bridge; no source execution axiom. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JModel_x86.
require import BArray1024 PolynomialBlock Radix2ButterflyAlgebra ScaledInverseAlgebra.
require import MLDSAInverseFullSpec.
require MLDSALayer MLDSAInverseLayer MLDSAVirtualForward MLDSAEvaluationPoints.
require MLDSAInverseRootBridge0.
require MLDSAInverseRootBridge1.
require MLDSAInverseRootBridge2.
require MLDSAInverseRootBridge3.
require MLDSAInverseRootBridge4.
require MLDSAInverseRootBridge5.
require MLDSAInverseRootBridge6.
require MLDSAInverseRootBridge7.
import Ring.IntID.

op input_evaluations (ap:BArray1024.t) (coeff:int -> int) =
  forall i, 0<=i<256 => observe ap i %% 8380417 =
    eval coeff 0 256 (MLDSAEvaluationPoints.evaluation_point i) %% 8380417.

op coefficient_result (coeff:int -> int) (out:BArray1024.t) =
  MLDSAInverseFullSpec.output_bound out /\
  forall i, 0<=i<256 => observe out i %% 8380417 =
    (4294967296*coeff i) %% 8380417.

lemma inverse_trace_scaled (ap out:BArray1024.t) (trace:BArray1024.t list)
    (coeff:int -> int) :
  full_relation ap trace out =>
  eqmod 8380417 (MLDSAVirtualForward.forward coeff) (observe ap) 256 =>
  eqmod 8380417 (scale 256 (MLDSAVirtualForward.state0 coeff))
    (observe (nth witness trace 8)) 256.
proof.
move=> Hfull Hinitial.
have H0 : eqmod 8380417 (scale 1 (MLDSAVirtualForward.state8 coeff))
    (observe (nth witness trace 0)) 256.
+ by rewrite scale_one (initial_at ap out trace Hfull); exact Hinitial.
have C0 : unit_stage_certificate 8380417 128
    (MLDSALayer.roots (126)) (MLDSAInverseLayer.roots 255).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge0.stage0_reciprocal b Hb); done.
have H1 : eqmod 8380417 (scale 2 (MLDSAVirtualForward.state7 coeff))
    (observe (nth witness trace 1)) 256.
+ exact (scaled_stage_cancel 8380417 1 1 128
    (MLDSALayer.roots (126)) (MLDSAInverseLayer.roots 255)
    (MLDSAVirtualForward.state7 coeff) (MLDSAVirtualForward.state8 coeff)
    (observe (nth witness trace 0)) (observe (nth witness trace 1))
    _ C0 (MLDSAVirtualForward.stage7_integer coeff)
    (MLDSAInverseFullSpec.stage0_at ap out trace Hfull) H0); done.
have C1 : unit_stage_certificate 8380417 64
    (MLDSALayer.roots (62)) (MLDSAInverseLayer.roots 127).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge1.stage1_reciprocal b Hb); done.
have H2 : eqmod 8380417 (scale 4 (MLDSAVirtualForward.state6 coeff))
    (observe (nth witness trace 2)) 256.
+ exact (scaled_stage_cancel 8380417 2 2 64
    (MLDSALayer.roots (62)) (MLDSAInverseLayer.roots 127)
    (MLDSAVirtualForward.state6 coeff) (MLDSAVirtualForward.state7 coeff)
    (observe (nth witness trace 1)) (observe (nth witness trace 2))
    _ C1 (MLDSAVirtualForward.stage6_integer coeff)
    (MLDSAInverseFullSpec.stage1_at ap out trace Hfull) H1); done.
have C2 : unit_stage_certificate 8380417 32
    (MLDSALayer.roots (30)) (MLDSAInverseLayer.roots 63).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge2.stage2_reciprocal b Hb); done.
have H3 : eqmod 8380417 (scale 8 (MLDSAVirtualForward.state5 coeff))
    (observe (nth witness trace 3)) 256.
+ exact (scaled_stage_cancel 8380417 4 4 32
    (MLDSALayer.roots (30)) (MLDSAInverseLayer.roots 63)
    (MLDSAVirtualForward.state5 coeff) (MLDSAVirtualForward.state6 coeff)
    (observe (nth witness trace 2)) (observe (nth witness trace 3))
    _ C2 (MLDSAVirtualForward.stage5_integer coeff)
    (MLDSAInverseFullSpec.stage2_at ap out trace Hfull) H2); done.
have C3 : unit_stage_certificate 8380417 16
    (MLDSALayer.roots (14)) (MLDSAInverseLayer.roots 31).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge3.stage3_reciprocal b Hb); done.
have H4 : eqmod 8380417 (scale 16 (MLDSAVirtualForward.state4 coeff))
    (observe (nth witness trace 4)) 256.
+ exact (scaled_stage_cancel 8380417 8 8 16
    (MLDSALayer.roots (14)) (MLDSAInverseLayer.roots 31)
    (MLDSAVirtualForward.state4 coeff) (MLDSAVirtualForward.state5 coeff)
    (observe (nth witness trace 3)) (observe (nth witness trace 4))
    _ C3 (MLDSAVirtualForward.stage4_integer coeff)
    (MLDSAInverseFullSpec.stage3_at ap out trace Hfull) H3); done.
have C4 : unit_stage_certificate 8380417 8
    (MLDSALayer.roots (6)) (MLDSAInverseLayer.roots 15).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge4.stage4_reciprocal b Hb); done.
have H5 : eqmod 8380417 (scale 32 (MLDSAVirtualForward.state3 coeff))
    (observe (nth witness trace 5)) 256.
+ exact (scaled_stage_cancel 8380417 16 16 8
    (MLDSALayer.roots (6)) (MLDSAInverseLayer.roots 15)
    (MLDSAVirtualForward.state3 coeff) (MLDSAVirtualForward.state4 coeff)
    (observe (nth witness trace 4)) (observe (nth witness trace 5))
    _ C4 (MLDSAVirtualForward.stage3_integer coeff)
    (MLDSAInverseFullSpec.stage4_at ap out trace Hfull) H4); done.
have C5 : unit_stage_certificate 8380417 4
    (MLDSALayer.roots (2)) (MLDSAInverseLayer.roots 7).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge5.stage5_reciprocal b Hb); done.
have H6 : eqmod 8380417 (scale 64 (MLDSAVirtualForward.state2 coeff))
    (observe (nth witness trace 6)) 256.
+ exact (scaled_stage_cancel 8380417 32 32 4
    (MLDSALayer.roots (2)) (MLDSAInverseLayer.roots 7)
    (MLDSAVirtualForward.state2 coeff) (MLDSAVirtualForward.state3 coeff)
    (observe (nth witness trace 5)) (observe (nth witness trace 6))
    _ C5 (MLDSAVirtualForward.stage2_integer coeff)
    (MLDSAInverseFullSpec.stage5_at ap out trace Hfull) H5); done.
have C6 : unit_stage_certificate 8380417 2
    (MLDSALayer.roots (0)) (MLDSAInverseLayer.roots 3).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge6.stage6_reciprocal b Hb); done.
have H7 : eqmod 8380417 (scale 128 (MLDSAVirtualForward.state1 coeff))
    (observe (nth witness trace 7)) 256.
+ exact (scaled_stage_cancel 8380417 64 64 2
    (MLDSALayer.roots (0)) (MLDSAInverseLayer.roots 3)
    (MLDSAVirtualForward.state1 coeff) (MLDSAVirtualForward.state2 coeff)
    (observe (nth witness trace 6)) (observe (nth witness trace 7))
    _ C6 (MLDSAVirtualForward.stage1_integer coeff)
    (MLDSAInverseFullSpec.stage6_at ap out trace Hfull) H6); done.
have C7 : unit_stage_certificate 8380417 1
    (MLDSALayer.roots (-1)) (MLDSAInverseLayer.roots 1).
+ move=> b Hb; rewrite (MLDSAInverseRootBridge7.stage7_reciprocal b Hb); done.
have H8 : eqmod 8380417 (scale 256 (MLDSAVirtualForward.state0 coeff))
    (observe (nth witness trace 8)) 256.
+ exact (scaled_stage_cancel 8380417 128 128 1
    (MLDSALayer.roots (-1)) (MLDSAInverseLayer.roots 1)
    (MLDSAVirtualForward.state0 coeff) (MLDSAVirtualForward.state1 coeff)
    (observe (nth witness trace 7)) (observe (nth witness trace 8))
    _ C7 (MLDSAVirtualForward.stage0_integer coeff)
    (MLDSAInverseFullSpec.stage7_at ap out trace Hfull) H7); done.
exact H8.
qed.

lemma full_relation_polynomial (ap out:BArray1024.t) (trace:BArray1024.t list)
    (coeff:int -> int) :
  full_relation ap trace out => input_evaluations ap coeff =>
  coefficient_result coeff out.
proof.
move=> Hfull Heval.
have Hinitial : eqmod 8380417 (MLDSAVirtualForward.forward coeff) (observe ap) 256.
+ move=> i Hi.
  by rewrite (MLDSAVirtualForward.forward_evaluation coeff i Hi) -(Heval i Hi).
have Hraw := inverse_trace_scaled ap out trace coeff Hfull Hinitial.
have Hcoeff : eqmod 8380417 (scale 256 coeff) (observe (nth witness trace 8)) 256.
+ move=> i Hi.
  by move: (Hraw i Hi); rewrite /scale /MLDSAVirtualForward.state0 modzMmr.
have Hnorm : eqmod 8380417 (scale 16382 (observe (nth witness trace 8))) (observe out) 256.
+ move=> i Hi; rewrite /scale (mulrC 16382).
  by rewrite -(normalization_at ap out trace i Hfull Hi).
have H := mldsa_normalization coeff (observe (nth witness trace 8)) (observe out) Hcoeff Hnorm.
split; first exact (output_at ap out trace Hfull).
move=> i Hi; by rewrite -(H i Hi).
qed.
