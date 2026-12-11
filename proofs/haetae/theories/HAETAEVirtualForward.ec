(* M20 R1 port of the M19 constructive pure forward trace (HAETAE constants).
   Constructive pure HAETAE forward trace for arbitrary integer coefficients.
   The only reused semantic inputs are per-stage root-window certificates;
   no whole source/forward correctness theorem is imported. *)
require import AllCore IntDiv List Ring.
require import PolynomialBlock Radix2ButterflyAlgebra PureForwardEvaluation.
require HAETAELayer HAETAEEvaluationPoints.
require HAETAERootWindows0.
require HAETAERootWindows1.
require HAETAERootWindows2.
require HAETAERootWindows3.
require HAETAERootWindows4.
require HAETAERootWindows5.
require HAETAERootWindows6.
require HAETAERootWindows7.

op [opaque] state0 (a:int -> int) = fun i => a i %% 64513.
op [opaque] state1 (a:int -> int) = forward_apply 64513 128 (HAETAELayer.roots (0)) (state0 a).
op [opaque] state2 (a:int -> int) = forward_apply 64513 64 (HAETAELayer.roots (1)) (state1 a).
op [opaque] state3 (a:int -> int) = forward_apply 64513 32 (HAETAELayer.roots (3)) (state2 a).
op [opaque] state4 (a:int -> int) = forward_apply 64513 16 (HAETAELayer.roots (7)) (state3 a).
op [opaque] state5 (a:int -> int) = forward_apply 64513 8 (HAETAELayer.roots (15)) (state4 a).
op [opaque] state6 (a:int -> int) = forward_apply 64513 4 (HAETAELayer.roots (31)) (state5 a).
op [opaque] state7 (a:int -> int) = forward_apply 64513 2 (HAETAELayer.roots (63)) (state6 a).
op [opaque] state8 (a:int -> int) = forward_apply 64513 1 (HAETAELayer.roots (127)) (state7 a).

op state (a:int -> int) (j:int) = nth (fun (_:int) => 0) [state0 a; state1 a; state2 a; state3 a; state4 a; state5 a; state6 a; state7 a; state8 a] j.
op forward (a:int -> int) = state8 a.

lemma stage0_integer (a:int -> int) :
  forward_stage 64513 128 1 (HAETAELayer.roots (0)) (state0 a) (state1 a).
proof. rewrite /state1; apply forward_apply_stage; done. qed.

lemma stage1_integer (a:int -> int) :
  forward_stage 64513 64 2 (HAETAELayer.roots (1)) (state1 a) (state2 a).
proof. rewrite /state2; apply forward_apply_stage; done. qed.

lemma stage2_integer (a:int -> int) :
  forward_stage 64513 32 4 (HAETAELayer.roots (3)) (state2 a) (state3 a).
proof. rewrite /state3; apply forward_apply_stage; done. qed.

lemma stage3_integer (a:int -> int) :
  forward_stage 64513 16 8 (HAETAELayer.roots (7)) (state3 a) (state4 a).
proof. rewrite /state4; apply forward_apply_stage; done. qed.

lemma stage4_integer (a:int -> int) :
  forward_stage 64513 8 16 (HAETAELayer.roots (15)) (state4 a) (state5 a).
proof. rewrite /state5; apply forward_apply_stage; done. qed.

lemma stage5_integer (a:int -> int) :
  forward_stage 64513 4 32 (HAETAELayer.roots (31)) (state5 a) (state6 a).
proof. rewrite /state6; apply forward_apply_stage; done. qed.

lemma stage6_integer (a:int -> int) :
  forward_stage 64513 2 64 (HAETAELayer.roots (63)) (state6 a) (state7 a).
proof. rewrite /state7; apply forward_apply_stage; done. qed.

lemma stage7_integer (a:int -> int) :
  forward_stage 64513 1 128 (HAETAELayer.roots (127)) (state7 a) (state8 a).
proof. rewrite /state8; apply forward_apply_stage; done. qed.

lemma forward_evaluation (a:int -> int) (k:int) : 0<=k<256 =>
  forward a k %% 64513 =
  eval a 0 256 (HAETAEEvaluationPoints.evaluation_point k) %% 64513.
proof.
move=> Hk.
have E0 := PureForwardEvaluation.stage_evaluation (state0 a) (state1 a)
  64513 128 1 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (0)) _ Hk (stage0_integer a)
  (HAETAERootWindows0.point_power_0 k Hk); first done.
have E1 := PureForwardEvaluation.stage_evaluation (state1 a) (state2 a)
  64513 64 2 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (1)) _ Hk (stage1_integer a)
  (HAETAERootWindows1.point_power_1 k Hk); first done.
have E2 := PureForwardEvaluation.stage_evaluation (state2 a) (state3 a)
  64513 32 4 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (3)) _ Hk (stage2_integer a)
  (HAETAERootWindows2.point_power_2 k Hk); first done.
have E3 := PureForwardEvaluation.stage_evaluation (state3 a) (state4 a)
  64513 16 8 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (7)) _ Hk (stage3_integer a)
  (HAETAERootWindows3.point_power_3 k Hk); first done.
have E4 := PureForwardEvaluation.stage_evaluation (state4 a) (state5 a)
  64513 8 16 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (15)) _ Hk (stage4_integer a)
  (HAETAERootWindows4.point_power_4 k Hk); first done.
have E5 := PureForwardEvaluation.stage_evaluation (state5 a) (state6 a)
  64513 4 32 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (31)) _ Hk (stage5_integer a)
  (HAETAERootWindows5.point_power_5 k Hk); first done.
have E6 := PureForwardEvaluation.stage_evaluation (state6 a) (state7 a)
  64513 2 64 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (63)) _ Hk (stage6_integer a)
  (HAETAERootWindows6.point_power_6 k Hk); first done.
have E7 := PureForwardEvaluation.stage_evaluation (state7 a) (state8 a)
  64513 1 128 k (HAETAEEvaluationPoints.evaluation_point k)
  (HAETAELayer.roots (127)) _ Hk (stage7_integer a)
  (HAETAERootWindows7.point_power_7 k Hk); first done.
have Hdiv : k %/ 256 = 0 by apply divz_eqP; smt().
have Enorm : eval (state0 a) 0 256 (HAETAEEvaluationPoints.evaluation_point k) %% 64513 =
    eval a 0 256 (HAETAEEvaluationPoints.evaluation_point k) %% 64513.
+ apply eval_congr; first done.
  by move=> i Hi; rewrite /state0 /= modz_mod.
move: E0 E1 E2 E3 E4 E5 E6 E7.
rewrite Hdiv /= eval_one.
rewrite /forward.
move=> S0 S1 S2 S3 S4 S5 S6 S7.
by rewrite S7 S6 S5 S4 S3 S2 S1 S0 Enorm.
qed.

lemma level_member (i:int) : 0<=i<8 => i \in [0;1;2;3;4;5;6;7].
proof.
move=> Hi.
have E:Iota.iota_ 0 8=[0;1;2;3;4;5;6;7].
+ by rewrite (Iota.iotaS 0 7) 1:// (Iota.iotaS 1 6) 1://
    (Iota.iotaS 2 5) 1:// (Iota.iotaS 3 4) 1://
    (Iota.iotaS 4 3) 1:// (Iota.iotaS 5 2) 1://
    (Iota.iotaS 6 1) 1:// Iota.iota1.
by rewrite -E Iota.mema_iota /=.
qed.

lemma stage_at (a:int -> int) (level:int) : 0<=level<8 =>
  forward_stage 64513 (2^level) (2^(7-level))
    (HAETAELayer.roots (2^(7-level)-1))
    (state a (7-level)) (state a (8-level)).
proof.
move=> Hl.
have H : all (fun level =>
  forward_stage 64513 (2^level) (2^(7-level))
    (HAETAELayer.roots (2^(7-level)-1))
    (state a (7-level)) (state a (8-level))) [0;1;2;3;4;5;6;7].
+ rewrite /state /=.
  split; first exact (stage7_integer a).
  split; first exact (stage6_integer a).
  split; first exact (stage5_integer a).
  split; first exact (stage4_integer a).
  split; first exact (stage3_integer a).
  split; first exact (stage2_integer a).
  split; first exact (stage1_integer a).
  exact (stage0_integer a).
rewrite allP in H; exact (H level (level_member level Hl)).
qed.

lemma state_first (a:int -> int) : state a 0 = (fun i => a i %% 64513).
proof. by rewrite /state /state0 /=. qed.

lemma state_last (a:int -> int) : state a 8 = forward a.
proof. by rewrite /state /forward /=. qed.
