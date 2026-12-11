(* Source trace specification, retaining bounds and final scaling explicitly. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JModel_x86.
require import BArray1024 MLDSAInverseTarget Radix2ButterflyAlgebra.
require MLDSAInverseLayer MLDSAInverseNormalize.
require import MLDSAInverseInstances0.
require import MLDSAInverseInstances1.
require import MLDSAInverseInstances2.
require import MLDSAInverseInstances3.
require import MLDSAInverseInstances4.
require import MLDSAInverseInstances5.
require import MLDSAInverseInstances6.
require import MLDSAInverseInstances7.
import Ring.IntID.
op observe = MLDSAInverseLayer.observe.
op input_bound = Layer0.input_bound.
op output_bound = MLDSAInverseNormalize.output_bound.
op full_relation (ap:BArray1024.t) (trace:BArray1024.t list) (out:BArray1024.t) =
  size trace=9 /\
  nth witness trace 0=ap /\
  Layer0.Shared.stage (nth witness trace 0) (nth witness trace 1) 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage (nth witness trace 1) (nth witness trace 2) 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage (nth witness trace 2) (nth witness trace 3) 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer3.Shared.stage (nth witness trace 3) (nth witness trace 4) 8 16 (MLDSAInverseLayer.roots 31) /\
  Layer4.Shared.stage (nth witness trace 4) (nth witness trace 5) 16 8 (MLDSAInverseLayer.roots 15) /\
  Layer5.Shared.stage (nth witness trace 5) (nth witness trace 6) 32 4 (MLDSAInverseLayer.roots 7) /\
  Layer6.Shared.stage (nth witness trace 6) (nth witness trace 7) 64 2 (MLDSAInverseLayer.roots 3) /\
  Layer7.Shared.stage (nth witness trace 7) (nth witness trace 8) 128 1 (MLDSAInverseLayer.roots 1) /\
  Layer7.output_bound (nth witness trace 8) /\
  MLDSAInverseNormalize.output_bound out /\
  MLDSAInverseNormalize.normalized (nth witness trace 8) out.

lemma initial_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out => nth witness trace 0=ap.
proof. by move=> [_ [H _]]. qed.
lemma output_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out => output_bound out.
proof. move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact Hbound. qed.
lemma normalization_at (ap out:BArray1024.t) (trace:BArray1024.t list) (i:int) :
  full_relation ap trace out => 0<=i<256 =>
  observe out i %% 8380417=(observe (nth witness trace 8) i*16382) %% 8380417.
proof. move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]] Hi; exact (Hnorm i Hi). qed.

lemma stage0_integer (a b:BArray1024.t) :
  Layer0.Shared.stage a b 1 128 (MLDSAInverseLayer.roots 255) =>
  inverse_stage 8380417 1 1 128 (MLDSAInverseLayer.roots 255) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 255 block) _).
qed.

lemma stage0_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 1 128 (MLDSAInverseLayer.roots 255)
    (observe (nth witness trace 0)) (observe (nth witness trace 1)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage0_integer _ _ H0).
qed.

lemma stage1_integer (a b:BArray1024.t) :
  Layer1.Shared.stage a b 2 64 (MLDSAInverseLayer.roots 127) =>
  inverse_stage 8380417 1 2 64 (MLDSAInverseLayer.roots 127) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 127 block) _).
qed.

lemma stage1_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 2 64 (MLDSAInverseLayer.roots 127)
    (observe (nth witness trace 1)) (observe (nth witness trace 2)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage1_integer _ _ H1).
qed.

lemma stage2_integer (a b:BArray1024.t) :
  Layer2.Shared.stage a b 4 32 (MLDSAInverseLayer.roots 63) =>
  inverse_stage 8380417 1 4 32 (MLDSAInverseLayer.roots 63) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 63 block) _).
qed.

lemma stage2_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 4 32 (MLDSAInverseLayer.roots 63)
    (observe (nth witness trace 2)) (observe (nth witness trace 3)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage2_integer _ _ H2).
qed.

lemma stage3_integer (a b:BArray1024.t) :
  Layer3.Shared.stage a b 8 16 (MLDSAInverseLayer.roots 31) =>
  inverse_stage 8380417 1 8 16 (MLDSAInverseLayer.roots 31) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 31 block) _).
qed.

lemma stage3_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 8 16 (MLDSAInverseLayer.roots 31)
    (observe (nth witness trace 3)) (observe (nth witness trace 4)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage3_integer _ _ H3).
qed.

lemma stage4_integer (a b:BArray1024.t) :
  Layer4.Shared.stage a b 16 8 (MLDSAInverseLayer.roots 15) =>
  inverse_stage 8380417 1 16 8 (MLDSAInverseLayer.roots 15) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 15 block) _).
qed.

lemma stage4_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 16 8 (MLDSAInverseLayer.roots 15)
    (observe (nth witness trace 4)) (observe (nth witness trace 5)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage4_integer _ _ H4).
qed.

lemma stage5_integer (a b:BArray1024.t) :
  Layer5.Shared.stage a b 32 4 (MLDSAInverseLayer.roots 7) =>
  inverse_stage 8380417 1 32 4 (MLDSAInverseLayer.roots 7) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 7 block) _).
qed.

lemma stage5_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 32 4 (MLDSAInverseLayer.roots 7)
    (observe (nth witness trace 5)) (observe (nth witness trace 6)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage5_integer _ _ H5).
qed.

lemma stage6_integer (a b:BArray1024.t) :
  Layer6.Shared.stage a b 64 2 (MLDSAInverseLayer.roots 3) =>
  inverse_stage 8380417 1 64 2 (MLDSAInverseLayer.roots 3) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 3 block) _).
qed.

lemma stage6_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 64 2 (MLDSAInverseLayer.roots 3)
    (observe (nth witness trace 6)) (observe (nth witness trace 7)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage6_integer _ _ H6).
qed.

lemma stage7_integer (a b:BArray1024.t) :
  Layer7.Shared.stage a b 128 1 (MLDSAInverseLayer.roots 1) =>
  inverse_stage 8380417 1 128 1 (MLDSAInverseLayer.roots 1) (observe a) (observe b).
proof.
move=> H block offset Hb Hk.
have [_ [_ [Hl Hr]]]:=H block Hb offset Hk.
rewrite /inverse_pair /=; split; first exact Hl.
by rewrite (mulrC (MLDSAInverseLayer.roots 1 block) _).
qed.

lemma stage7_at (ap out:BArray1024.t) (trace:BArray1024.t list) :
  full_relation ap trace out =>
  inverse_stage 8380417 1 128 1 (MLDSAInverseLayer.roots 1)
    (observe (nth witness trace 7)) (observe (nth witness trace 8)).
proof.
move=> [Hs [Hfirst [H0 [H1 [H2 [H3 [H4 [H5 [H6 [H7 [Hraw [Hbound Hnorm]]]]]]]]]]]]; exact (stage7_integer _ _ H7).
qed.

lemma stage_at (ap out:BArray1024.t) (trace:BArray1024.t list) (level:int) :
  full_relation ap trace out => 0<=level<8 =>
  inverse_stage 8380417 1 (2^level) (2^(7-level))
    (MLDSAInverseLayer.roots (2^(8-level)-1))
    (observe (nth witness trace level)) (observe (nth witness trace (level+1))).
proof.
move=> H Hl.
case (level=0) => E0; first by rewrite E0 /=; exact (stage0_at ap out trace H).
case (level=1) => E1; first by rewrite E1 /=; exact (stage1_at ap out trace H).
case (level=2) => E2; first by rewrite E2 /=; exact (stage2_at ap out trace H).
case (level=3) => E3; first by rewrite E3 /=; exact (stage3_at ap out trace H).
case (level=4) => E4; first by rewrite E4 /=; exact (stage4_at ap out trace H).
case (level=5) => E5; first by rewrite E5 /=; exact (stage5_at ap out trace H).
case (level=6) => E6; first by rewrite E6 /=; exact (stage6_at ap out trace H).
have -> : level=7 by smt().
by simplify; exact (stage7_at ap out trace H).
qed.
