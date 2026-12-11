(* Constructive pure ML-DSA forward trace for arbitrary integer coefficients.
   The only reused semantic inputs are per-stage root-window certificates;
   no whole source/forward correctness theorem is imported. *)
require import AllCore IntDiv List Ring.
require import PolynomialBlock Radix2ButterflyAlgebra PureForwardEvaluation.
require MLDSALayer MLDSAEvaluationPoints.
require MLDSARootWindows0.
require MLDSARootWindows1.
require MLDSARootWindows2.
require MLDSARootWindows3.
require MLDSARootWindows4.
require MLDSARootWindows5.
require MLDSARootWindows6.
require MLDSARootWindows7.

op [opaque] state0 (a:int -> int) = fun i => a i %% 8380417.
op [opaque] state1 (a:int -> int) = forward_apply 8380417 128 (MLDSALayer.roots (-1)) (state0 a).
op [opaque] state2 (a:int -> int) = forward_apply 8380417 64 (MLDSALayer.roots (0)) (state1 a).
op [opaque] state3 (a:int -> int) = forward_apply 8380417 32 (MLDSALayer.roots (2)) (state2 a).
op [opaque] state4 (a:int -> int) = forward_apply 8380417 16 (MLDSALayer.roots (6)) (state3 a).
op [opaque] state5 (a:int -> int) = forward_apply 8380417 8 (MLDSALayer.roots (14)) (state4 a).
op [opaque] state6 (a:int -> int) = forward_apply 8380417 4 (MLDSALayer.roots (30)) (state5 a).
op [opaque] state7 (a:int -> int) = forward_apply 8380417 2 (MLDSALayer.roots (62)) (state6 a).
op [opaque] state8 (a:int -> int) = forward_apply 8380417 1 (MLDSALayer.roots (126)) (state7 a).

op state (a:int -> int) (j:int) = nth (fun (_:int) => 0) [state0 a; state1 a; state2 a; state3 a; state4 a; state5 a; state6 a; state7 a; state8 a] j.
op forward (a:int -> int) = state8 a.

lemma stage0_integer (a:int -> int) :
  forward_stage 8380417 128 1 (MLDSALayer.roots (-1)) (state0 a) (state1 a).
proof. rewrite /state1; apply forward_apply_stage; done. qed.

lemma stage1_integer (a:int -> int) :
  forward_stage 8380417 64 2 (MLDSALayer.roots (0)) (state1 a) (state2 a).
proof. rewrite /state2; apply forward_apply_stage; done. qed.

lemma stage2_integer (a:int -> int) :
  forward_stage 8380417 32 4 (MLDSALayer.roots (2)) (state2 a) (state3 a).
proof. rewrite /state3; apply forward_apply_stage; done. qed.

lemma stage3_integer (a:int -> int) :
  forward_stage 8380417 16 8 (MLDSALayer.roots (6)) (state3 a) (state4 a).
proof. rewrite /state4; apply forward_apply_stage; done. qed.

lemma stage4_integer (a:int -> int) :
  forward_stage 8380417 8 16 (MLDSALayer.roots (14)) (state4 a) (state5 a).
proof. rewrite /state5; apply forward_apply_stage; done. qed.

lemma stage5_integer (a:int -> int) :
  forward_stage 8380417 4 32 (MLDSALayer.roots (30)) (state5 a) (state6 a).
proof. rewrite /state6; apply forward_apply_stage; done. qed.

lemma stage6_integer (a:int -> int) :
  forward_stage 8380417 2 64 (MLDSALayer.roots (62)) (state6 a) (state7 a).
proof. rewrite /state7; apply forward_apply_stage; done. qed.

lemma stage7_integer (a:int -> int) :
  forward_stage 8380417 1 128 (MLDSALayer.roots (126)) (state7 a) (state8 a).
proof. rewrite /state8; apply forward_apply_stage; done. qed.

lemma forward_evaluation (a:int -> int) (k:int) : 0<=k<256 =>
  forward a k %% 8380417 =
  eval a 0 256 (MLDSAEvaluationPoints.evaluation_point k) %% 8380417.
proof.
move=> Hk.
have E0 := PureForwardEvaluation.stage_evaluation (state0 a) (state1 a)
  8380417 128 1 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (-1)) _ Hk (stage0_integer a)
  (MLDSARootWindows0.point_power_0 k Hk); first done.
have E1 := PureForwardEvaluation.stage_evaluation (state1 a) (state2 a)
  8380417 64 2 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (0)) _ Hk (stage1_integer a)
  (MLDSARootWindows1.point_power_1 k Hk); first done.
have E2 := PureForwardEvaluation.stage_evaluation (state2 a) (state3 a)
  8380417 32 4 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (2)) _ Hk (stage2_integer a)
  (MLDSARootWindows2.point_power_2 k Hk); first done.
have E3 := PureForwardEvaluation.stage_evaluation (state3 a) (state4 a)
  8380417 16 8 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (6)) _ Hk (stage3_integer a)
  (MLDSARootWindows3.point_power_3 k Hk); first done.
have E4 := PureForwardEvaluation.stage_evaluation (state4 a) (state5 a)
  8380417 8 16 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (14)) _ Hk (stage4_integer a)
  (MLDSARootWindows4.point_power_4 k Hk); first done.
have E5 := PureForwardEvaluation.stage_evaluation (state5 a) (state6 a)
  8380417 4 32 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (30)) _ Hk (stage5_integer a)
  (MLDSARootWindows5.point_power_5 k Hk); first done.
have E6 := PureForwardEvaluation.stage_evaluation (state6 a) (state7 a)
  8380417 2 64 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (62)) _ Hk (stage6_integer a)
  (MLDSARootWindows6.point_power_6 k Hk); first done.
have E7 := PureForwardEvaluation.stage_evaluation (state7 a) (state8 a)
  8380417 1 128 k (MLDSAEvaluationPoints.evaluation_point k)
  (MLDSALayer.roots (126)) _ Hk (stage7_integer a)
  (MLDSARootWindows7.point_power_7 k Hk); first done.
have Hdiv : k %/ 256 = 0 by apply divz_eqP; smt().
have Enorm : eval (state0 a) 0 256 (MLDSAEvaluationPoints.evaluation_point k) %% 8380417 =
    eval a 0 256 (MLDSAEvaluationPoints.evaluation_point k) %% 8380417.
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
  forward_stage 8380417 (2^level) (2^(7-level))
    (MLDSALayer.roots (2^(7-level)-2))
    (state a (7-level)) (state a (8-level)).
proof.
move=> Hl.
have H : all (fun level =>
  forward_stage 8380417 (2^level) (2^(7-level))
    (MLDSALayer.roots (2^(7-level)-2))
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

lemma state_first (a:int -> int) : state a 0 = (fun i => a i %% 8380417).
proof. by rewrite /state /state0 /=. qed.

lemma state_last (a:int -> int) : state a 8 = forward a.
proof. by rewrite /state /forward /=. qed.
