(* M20 R2 adapter: constructive pure ML-KEM forward trace (seven binary layers,
   degree-two leaves) for arbitrary integer coefficients, and its residue
   meaning via the parity extension NegacyclicParity. Reused unchanged:
   M10 MLKEMLayer.roots, MLKEMResiduePoints, MLKEMRootWindows0-6 and the
   generic M19 PureForwardEvaluation. *)
require import AllCore IntDiv List Ring.
require import PolynomialBlock Radix2ButterflyAlgebra PureForwardEvaluation NegacyclicParity.
require MLKEMLayer MLKEMResiduePoints.
require MLKEMRootWindows0.
require MLKEMRootWindows1.
require MLKEMRootWindows2.
require MLKEMRootWindows3.
require MLKEMRootWindows4.
require MLKEMRootWindows5.
require MLKEMRootWindows6.

op [opaque] state0 (a:int -> int) = fun i => a i %% 3329.
op [opaque] state1 (a:int -> int) = forward_apply 3329 128 (MLKEMLayer.roots (0)) (state0 a).
op [opaque] state2 (a:int -> int) = forward_apply 3329 64 (MLKEMLayer.roots (1)) (state1 a).
op [opaque] state3 (a:int -> int) = forward_apply 3329 32 (MLKEMLayer.roots (3)) (state2 a).
op [opaque] state4 (a:int -> int) = forward_apply 3329 16 (MLKEMLayer.roots (7)) (state3 a).
op [opaque] state5 (a:int -> int) = forward_apply 3329 8 (MLKEMLayer.roots (15)) (state4 a).
op [opaque] state6 (a:int -> int) = forward_apply 3329 4 (MLKEMLayer.roots (31)) (state5 a).
op [opaque] state7 (a:int -> int) = forward_apply 3329 2 (MLKEMLayer.roots (63)) (state6 a).

op state (a:int -> int) (j:int) =
  nth (fun (_:int) => 0) [state0 a; state1 a; state2 a; state3 a; state4 a; state5 a; state6 a; state7 a] j.
op forward (a:int -> int) = state7 a.

lemma stage0_integer (a:int -> int) :
  forward_stage 3329 128 1 (MLKEMLayer.roots (0)) (state0 a) (state1 a).
proof. rewrite /state1; apply forward_apply_stage; done. qed.

lemma stage1_integer (a:int -> int) :
  forward_stage 3329 64 2 (MLKEMLayer.roots (1)) (state1 a) (state2 a).
proof. rewrite /state2; apply forward_apply_stage; done. qed.

lemma stage2_integer (a:int -> int) :
  forward_stage 3329 32 4 (MLKEMLayer.roots (3)) (state2 a) (state3 a).
proof. rewrite /state3; apply forward_apply_stage; done. qed.

lemma stage3_integer (a:int -> int) :
  forward_stage 3329 16 8 (MLKEMLayer.roots (7)) (state3 a) (state4 a).
proof. rewrite /state4; apply forward_apply_stage; done. qed.

lemma stage4_integer (a:int -> int) :
  forward_stage 3329 8 16 (MLKEMLayer.roots (15)) (state4 a) (state5 a).
proof. rewrite /state5; apply forward_apply_stage; done. qed.

lemma stage5_integer (a:int -> int) :
  forward_stage 3329 4 32 (MLKEMLayer.roots (31)) (state5 a) (state6 a).
proof. rewrite /state6; apply forward_apply_stage; done. qed.

lemma stage6_integer (a:int -> int) :
  forward_stage 3329 2 64 (MLKEMLayer.roots (63)) (state6 a) (state7 a).
proof. rewrite /state7; apply forward_apply_stage; done. qed.
lemma ev_stage0 (a:int -> int) :
  forward_stage 3329 64 1 (MLKEMLayer.roots (0)) (ev (state0 a)) (ev (state1 a)).
proof.
rewrite /state1 (_ : 128 = 2 * 64) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma ev_stage1 (a:int -> int) :
  forward_stage 3329 32 2 (MLKEMLayer.roots (1)) (ev (state1 a)) (ev (state2 a)).
proof.
rewrite /state2 (_ : 64 = 2 * 32) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma ev_stage2 (a:int -> int) :
  forward_stage 3329 16 4 (MLKEMLayer.roots (3)) (ev (state2 a)) (ev (state3 a)).
proof.
rewrite /state3 (_ : 32 = 2 * 16) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma ev_stage3 (a:int -> int) :
  forward_stage 3329 8 8 (MLKEMLayer.roots (7)) (ev (state3 a)) (ev (state4 a)).
proof.
rewrite /state4 (_ : 16 = 2 * 8) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma ev_stage4 (a:int -> int) :
  forward_stage 3329 4 16 (MLKEMLayer.roots (15)) (ev (state4 a)) (ev (state5 a)).
proof.
rewrite /state5 (_ : 8 = 2 * 4) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma ev_stage5 (a:int -> int) :
  forward_stage 3329 2 32 (MLKEMLayer.roots (31)) (ev (state5 a)) (ev (state6 a)).
proof.
rewrite /state6 (_ : 4 = 2 * 2) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma ev_stage6 (a:int -> int) :
  forward_stage 3329 1 64 (MLKEMLayer.roots (63)) (ev (state6 a)) (ev (state7 a)).
proof.
rewrite /state7 (_ : 2 = 2 * 1) // forward_apply_even //.
by apply forward_apply_stage.
qed.
lemma od_stage0 (a:int -> int) :
  forward_stage 3329 64 1 (MLKEMLayer.roots (0)) (od (state0 a)) (od (state1 a)).
proof.
rewrite /state1 (_ : 128 = 2 * 64) // forward_apply_odd //.
by apply forward_apply_stage.
qed.
lemma od_stage1 (a:int -> int) :
  forward_stage 3329 32 2 (MLKEMLayer.roots (1)) (od (state1 a)) (od (state2 a)).
proof.
rewrite /state2 (_ : 64 = 2 * 32) // forward_apply_odd //.
by apply forward_apply_stage.
qed.
lemma od_stage2 (a:int -> int) :
  forward_stage 3329 16 4 (MLKEMLayer.roots (3)) (od (state2 a)) (od (state3 a)).
proof.
rewrite /state3 (_ : 32 = 2 * 16) // forward_apply_odd //.
by apply forward_apply_stage.
qed.
lemma od_stage3 (a:int -> int) :
  forward_stage 3329 8 8 (MLKEMLayer.roots (7)) (od (state3 a)) (od (state4 a)).
proof.
rewrite /state4 (_ : 16 = 2 * 8) // forward_apply_odd //.
by apply forward_apply_stage.
qed.
lemma od_stage4 (a:int -> int) :
  forward_stage 3329 4 16 (MLKEMLayer.roots (15)) (od (state4 a)) (od (state5 a)).
proof.
rewrite /state5 (_ : 8 = 2 * 4) // forward_apply_odd //.
by apply forward_apply_stage.
qed.
lemma od_stage5 (a:int -> int) :
  forward_stage 3329 2 32 (MLKEMLayer.roots (31)) (od (state5 a)) (od (state6 a)).
proof.
rewrite /state6 (_ : 4 = 2 * 2) // forward_apply_odd //.
by apply forward_apply_stage.
qed.
lemma od_stage6 (a:int -> int) :
  forward_stage 3329 1 64 (MLKEMLayer.roots (63)) (od (state6 a)) (od (state7 a)).
proof.
rewrite /state7 (_ : 2 = 2 * 1) // forward_apply_odd //.
by apply forward_apply_stage.
qed.

lemma parity_residue_ev (a:int -> int) (k:int) : 0 <= k < 128 =>
  ev (state7 a) k %% 3329 = eval (ev a) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329.
proof.
move=> Hk.
have E0 := PureForwardEvaluation.stage_evaluation (ev (state0 a)) (ev (state1 a))
  3329 64 1 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (0)) _ Hk
  (ev_stage0 a) (MLKEMRootWindows0.point_power_0 k Hk); first done.
have E1 := PureForwardEvaluation.stage_evaluation (ev (state1 a)) (ev (state2 a))
  3329 32 2 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (1)) _ Hk
  (ev_stage1 a) (MLKEMRootWindows1.point_power_1 k Hk); first done.
have E2 := PureForwardEvaluation.stage_evaluation (ev (state2 a)) (ev (state3 a))
  3329 16 4 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (3)) _ Hk
  (ev_stage2 a) (MLKEMRootWindows2.point_power_2 k Hk); first done.
have E3 := PureForwardEvaluation.stage_evaluation (ev (state3 a)) (ev (state4 a))
  3329 8 8 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (7)) _ Hk
  (ev_stage3 a) (MLKEMRootWindows3.point_power_3 k Hk); first done.
have E4 := PureForwardEvaluation.stage_evaluation (ev (state4 a)) (ev (state5 a))
  3329 4 16 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (15)) _ Hk
  (ev_stage4 a) (MLKEMRootWindows4.point_power_4 k Hk); first done.
have E5 := PureForwardEvaluation.stage_evaluation (ev (state5 a)) (ev (state6 a))
  3329 2 32 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (31)) _ Hk
  (ev_stage5 a) (MLKEMRootWindows5.point_power_5 k Hk); first done.
have E6 := PureForwardEvaluation.stage_evaluation (ev (state6 a)) (ev (state7 a))
  3329 1 64 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (63)) _ Hk
  (ev_stage6 a) (MLKEMRootWindows6.point_power_6 k Hk); first done.
have Hdiv : k %/ 128 = 0 by apply divz_eqP; smt().
have Enorm : eval (ev (state0 a)) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329 =
    eval (ev a) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329.
+ apply eval_congr; first done.
  by move=> i Hi; rewrite /ev /state0 /= modz_mod.
move: E0 E1 E2 E3 E4 E5 E6.
rewrite Hdiv /= eval_one.
move=> S0 S1 S2 S3 S4 S5 S6.
by rewrite S6 S5 S4 S3 S2 S1 S0 Enorm.
qed.

lemma parity_residue_od (a:int -> int) (k:int) : 0 <= k < 128 =>
  od (state7 a) k %% 3329 = eval (od a) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329.
proof.
move=> Hk.
have E0 := PureForwardEvaluation.stage_evaluation (od (state0 a)) (od (state1 a))
  3329 64 1 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (0)) _ Hk
  (od_stage0 a) (MLKEMRootWindows0.point_power_0 k Hk); first done.
have E1 := PureForwardEvaluation.stage_evaluation (od (state1 a)) (od (state2 a))
  3329 32 2 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (1)) _ Hk
  (od_stage1 a) (MLKEMRootWindows1.point_power_1 k Hk); first done.
have E2 := PureForwardEvaluation.stage_evaluation (od (state2 a)) (od (state3 a))
  3329 16 4 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (3)) _ Hk
  (od_stage2 a) (MLKEMRootWindows2.point_power_2 k Hk); first done.
have E3 := PureForwardEvaluation.stage_evaluation (od (state3 a)) (od (state4 a))
  3329 8 8 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (7)) _ Hk
  (od_stage3 a) (MLKEMRootWindows3.point_power_3 k Hk); first done.
have E4 := PureForwardEvaluation.stage_evaluation (od (state4 a)) (od (state5 a))
  3329 4 16 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (15)) _ Hk
  (od_stage4 a) (MLKEMRootWindows4.point_power_4 k Hk); first done.
have E5 := PureForwardEvaluation.stage_evaluation (od (state5 a)) (od (state6 a))
  3329 2 32 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (31)) _ Hk
  (od_stage5 a) (MLKEMRootWindows5.point_power_5 k Hk); first done.
have E6 := PureForwardEvaluation.stage_evaluation (od (state6 a)) (od (state7 a))
  3329 1 64 k (MLKEMResiduePoints.residue_point k) (MLKEMLayer.roots (63)) _ Hk
  (od_stage6 a) (MLKEMRootWindows6.point_power_6 k Hk); first done.
have Hdiv : k %/ 128 = 0 by apply divz_eqP; smt().
have Enorm : eval (od (state0 a)) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329 =
    eval (od a) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329.
+ apply eval_congr; first done.
  by move=> i Hi; rewrite /od /state0 /= modz_mod.
move: E0 E1 E2 E3 E4 E5 E6.
rewrite Hdiv /= eval_one.
move=> S0 S1 S2 S3 S4 S5 S6.
by rewrite S6 S5 S4 S3 S2 S1 S0 Enorm.
qed.
