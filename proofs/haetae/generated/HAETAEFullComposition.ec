(* Generated composition using the frozen layer theorem. *)
require import AllCore IntDiv List.
from Jasmin require import JWord JModel_x86.
require import BArray1024 HAETAELayerView HAETAEFullView.
require import HAETAEFullInstances0.
require import HAETAEFullInstances1.
require import HAETAEFullInstances2.
require import HAETAEFullInstances3.
require import HAETAEFullInstances4.
require import HAETAEFullInstances5.
require import HAETAEFullInstances6.
require import HAETAEFullInstances7.

lemma bound_seam_0 (a : BArray1024.t) :
  Layer0.output_bound a => Layer1.input_bound a.
proof.
by rewrite /Layer0.output_bound /Layer0.output_before
  /Layer0.bounded /Layer1.input_bound.
qed.

lemma bound_seam_1 (a : BArray1024.t) :
  Layer1.output_bound a => Layer2.input_bound a.
proof.
by rewrite /Layer1.output_bound /Layer1.output_before
  /Layer1.bounded /Layer2.input_bound.
qed.

lemma bound_seam_2 (a : BArray1024.t) :
  Layer2.output_bound a => Layer3.input_bound a.
proof.
by rewrite /Layer2.output_bound /Layer2.output_before
  /Layer2.bounded /Layer3.input_bound.
qed.

lemma bound_seam_3 (a : BArray1024.t) :
  Layer3.output_bound a => Layer4.input_bound a.
proof.
by rewrite /Layer3.output_bound /Layer3.output_before
  /Layer3.bounded /Layer4.input_bound.
qed.

lemma bound_seam_4 (a : BArray1024.t) :
  Layer4.output_bound a => Layer5.input_bound a.
proof.
by rewrite /Layer4.output_bound /Layer4.output_before
  /Layer4.bounded /Layer5.input_bound.
qed.

lemma bound_seam_5 (a : BArray1024.t) :
  Layer5.output_bound a => Layer6.input_bound a.
proof.
by rewrite /Layer5.output_bound /Layer5.output_before
  /Layer5.bounded /Layer6.input_bound.
qed.

lemma bound_seam_6 (a : BArray1024.t) :
  Layer6.output_bound a => Layer7.input_bound a.
proof.
by rewrite /Layer6.output_bound /Layer6.output_before
  /Layer6.bounded /Layer7.input_bound.
qed.

op full_relation (ap:BArray1024.t) (trace:BArray1024.t list) (out:BArray1024.t) : bool =
  size trace = 9 /\
  nth witness trace 0 = ap /\
  nth witness trace 8 = out /\
  Layer0.Shared.stage (nth witness trace 0) (nth witness trace 1) 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage (nth witness trace 1) (nth witness trace 2) 64 2 (HAETAELayer.roots 1) /\
  Layer2.Shared.stage (nth witness trace 2) (nth witness trace 3) 32 4 (HAETAELayer.roots 3) /\
  Layer3.Shared.stage (nth witness trace 3) (nth witness trace 4) 16 8 (HAETAELayer.roots 7) /\
  Layer4.Shared.stage (nth witness trace 4) (nth witness trace 5) 8 16 (HAETAELayer.roots 15) /\
  Layer5.Shared.stage (nth witness trace 5) (nth witness trace 6) 4 32 (HAETAELayer.roots 31) /\
  Layer6.Shared.stage (nth witness trace 6) (nth witness trace 7) 2 64 (HAETAELayer.roots 63) /\
  Layer7.Shared.stage (nth witness trace 7) (nth witness trace 8) 1 128 (HAETAELayer.roots 127) /\
  Layer7.output_bound out.

lemma full_functional (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [HAETAEFullView.full_trace : rp=ap ==> full_relation ap res.`1 res.`2 /\ res.`3=255 /\ res.`4=0].
proof.
move=> Hinput.
proc.
seq 5 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer0.output_bound a1 /\
  rp=a1 /\
  counter=1 /\
  width=64).
+ wp; call (layer0_layer_functional ap Hinput); auto => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage a1 a2 64 2 (HAETAELayer.roots 1) /\
  Layer1.output_bound a2 /\
  rp=a2 /\
  counter=3 /\
  width=32).
+ wp; ecall (layer1_layer_call a1); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage a1 a2 64 2 (HAETAELayer.roots 1) /\
  Layer2.Shared.stage a2 a3 32 4 (HAETAELayer.roots 3) /\
  Layer2.output_bound a3 /\
  rp=a3 /\
  counter=7 /\
  width=16).
+ wp; ecall (layer2_layer_call a2); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage a1 a2 64 2 (HAETAELayer.roots 1) /\
  Layer2.Shared.stage a2 a3 32 4 (HAETAELayer.roots 3) /\
  Layer3.Shared.stage a3 a4 16 8 (HAETAELayer.roots 7) /\
  Layer3.output_bound a4 /\
  rp=a4 /\
  counter=15 /\
  width=8).
+ wp; ecall (layer3_layer_call a3); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage a1 a2 64 2 (HAETAELayer.roots 1) /\
  Layer2.Shared.stage a2 a3 32 4 (HAETAELayer.roots 3) /\
  Layer3.Shared.stage a3 a4 16 8 (HAETAELayer.roots 7) /\
  Layer4.Shared.stage a4 a5 8 16 (HAETAELayer.roots 15) /\
  Layer4.output_bound a5 /\
  rp=a5 /\
  counter=31 /\
  width=4).
+ wp; ecall (layer4_layer_call a4); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage a1 a2 64 2 (HAETAELayer.roots 1) /\
  Layer2.Shared.stage a2 a3 32 4 (HAETAELayer.roots 3) /\
  Layer3.Shared.stage a3 a4 16 8 (HAETAELayer.roots 7) /\
  Layer4.Shared.stage a4 a5 8 16 (HAETAELayer.roots 15) /\
  Layer5.Shared.stage a5 a6 4 32 (HAETAELayer.roots 31) /\
  Layer5.output_bound a6 /\
  rp=a6 /\
  counter=63 /\
  width=2).
+ wp; ecall (layer5_layer_call a5); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (HAETAELayer.roots 0) /\
  Layer1.Shared.stage a1 a2 64 2 (HAETAELayer.roots 1) /\
  Layer2.Shared.stage a2 a3 32 4 (HAETAELayer.roots 3) /\
  Layer3.Shared.stage a3 a4 16 8 (HAETAELayer.roots 7) /\
  Layer4.Shared.stage a4 a5 8 16 (HAETAELayer.roots 15) /\
  Layer5.Shared.stage a5 a6 4 32 (HAETAELayer.roots 31) /\
  Layer6.Shared.stage a6 a7 2 64 (HAETAELayer.roots 63) /\
  Layer6.output_bound a7 /\
  rp=a7 /\
  counter=127 /\
  width=1).
+ wp; ecall (layer6_layer_call a6); skip => />.
ecall (layer7_layer_call a7).
skip => />.
qed.

lemma full_control_total :
  phoare [HAETAEFullView.full_trace : true ==> res.`3=255 /\ res.`4=0] = 1%r.
proof.
proc.
call (Layer7.layer_control_total 1 128 127 _ _).
wp.
call (Layer6.layer_control_total 2 64 63 _ _).
wp.
call (Layer5.layer_control_total 4 32 31 _ _).
wp.
call (Layer4.layer_control_total 8 16 15 _ _).
wp.
call (Layer3.layer_control_total 16 8 7 _ _).
wp.
call (Layer2.layer_control_total 32 4 3 _ _).
wp.
call (Layer1.layer_control_total 64 2 1 _ _).
wp.
call (Layer0.layer_control_total 128 1 0 _ _).
wp.
auto => />.
qed.
lemma full_total (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [HAETAEFullView.full_trace : rp=ap ==> full_relation ap res.`1 res.`2 /\ res.`3=255 /\ res.`4=0] = 1%r.
proof.
move=> Hinput.
by conseq full_control_total (full_functional ap Hinput).
qed.
lemma full_result_functional (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [HAETAEFullView.full : rp=ap ==>
    exists trace, full_relation ap trace res].
proof.
move=> Hinput; proc.
call (full_functional ap Hinput).
skip => &hr Hrp; split; first exact Hrp.
move=> _ result [Hrel _].
by exists result.`1.
qed.
lemma full_result_total (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [HAETAEFullView.full : rp=ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hinput; proc.
call (full_total ap Hinput).
skip => &hr Hrp; split; first exact Hrp.
move=> _ result [Hrel _].
by exists result.`1.
qed.
