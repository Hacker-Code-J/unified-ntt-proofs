(* Composition of the eight actual inverse layer calls and final loop. *)
require import AllCore IntDiv List.
from Jasmin require import JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseFullView MLDSAInverseFullSpec.
require MLDSAInverseNormalize.
require import MLDSAInverseInstances0.
require import MLDSAInverseInstances1.
require import MLDSAInverseInstances2.
require import MLDSAInverseInstances3.
require import MLDSAInverseInstances4.
require import MLDSAInverseInstances5.
require import MLDSAInverseInstances6.
require import MLDSAInverseInstances7.
lemma bound_seam_0 (a:BArray1024.t) : Layer0.output_bound a => Layer1.input_bound a.
proof. by rewrite /Layer0.output_bound /Layer0.output_before /Layer0.bounded /Layer0.output_limit /Layer1.input_bound. qed.

lemma bound_seam_1 (a:BArray1024.t) : Layer1.output_bound a => Layer2.input_bound a.
proof. by rewrite /Layer1.output_bound /Layer1.output_before /Layer1.bounded /Layer1.output_limit /Layer2.input_bound. qed.

lemma bound_seam_2 (a:BArray1024.t) : Layer2.output_bound a => Layer3.input_bound a.
proof. by rewrite /Layer2.output_bound /Layer2.output_before /Layer2.bounded /Layer2.output_limit /Layer3.input_bound. qed.

lemma bound_seam_3 (a:BArray1024.t) : Layer3.output_bound a => Layer4.input_bound a.
proof. by rewrite /Layer3.output_bound /Layer3.output_before /Layer3.bounded /Layer3.output_limit /Layer4.input_bound. qed.

lemma bound_seam_4 (a:BArray1024.t) : Layer4.output_bound a => Layer5.input_bound a.
proof. by rewrite /Layer4.output_bound /Layer4.output_before /Layer4.bounded /Layer4.output_limit /Layer5.input_bound. qed.

lemma bound_seam_5 (a:BArray1024.t) : Layer5.output_bound a => Layer6.input_bound a.
proof. by rewrite /Layer5.output_bound /Layer5.output_before /Layer5.bounded /Layer5.output_limit /Layer6.input_bound. qed.

lemma bound_seam_6 (a:BArray1024.t) : Layer6.output_bound a => Layer7.input_bound a.
proof. by rewrite /Layer6.output_bound /Layer6.output_before /Layer6.bounded /Layer6.output_limit /Layer7.input_bound. qed.

lemma final_bound_seam (a:BArray1024.t) :
  Layer7.output_bound a => MLDSAInverseNormalize.input_bound a.
proof. by rewrite /Layer7.output_bound /Layer7.output_before /Layer7.bounded /Layer7.output_limit
  /MLDSAInverseNormalize.input_bound /MLDSAInverseNormalize.observe /MLDSAInverseLayer.observe. qed.

lemma full_functional (ap:BArray1024.t) : input_bound ap =>
  hoare [MLDSAInverseFullView.full_trace : rp=ap ==> full_relation ap res.`1 res.`2].
proof.
move=> Hi; proc.
seq 4 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer0.output_bound a1 /\
  rp=a1 /\
  counter=W64.of_int 127).
+ wp; call (layer0_functional ap Hi); auto => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer1.output_bound a2 /\
  rp=a2 /\
  counter=W64.of_int 63).
+ wp; ecall (layer1_call a1); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage a2 a3 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer2.output_bound a3 /\
  rp=a3 /\
  counter=W64.of_int 31).
+ wp; ecall (layer2_call a2); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage a2 a3 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer3.Shared.stage a3 a4 8 16 (MLDSAInverseLayer.roots 31) /\
  Layer3.output_bound a4 /\
  rp=a4 /\
  counter=W64.of_int 15).
+ wp; ecall (layer3_call a3); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage a2 a3 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer3.Shared.stage a3 a4 8 16 (MLDSAInverseLayer.roots 31) /\
  Layer4.Shared.stage a4 a5 16 8 (MLDSAInverseLayer.roots 15) /\
  Layer4.output_bound a5 /\
  rp=a5 /\
  counter=W64.of_int 7).
+ wp; ecall (layer4_call a4); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage a2 a3 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer3.Shared.stage a3 a4 8 16 (MLDSAInverseLayer.roots 31) /\
  Layer4.Shared.stage a4 a5 16 8 (MLDSAInverseLayer.roots 15) /\
  Layer5.Shared.stage a5 a6 32 4 (MLDSAInverseLayer.roots 7) /\
  Layer5.output_bound a6 /\
  rp=a6 /\
  counter=W64.of_int 3).
+ wp; ecall (layer5_call a5); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage a2 a3 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer3.Shared.stage a3 a4 8 16 (MLDSAInverseLayer.roots 31) /\
  Layer4.Shared.stage a4 a5 16 8 (MLDSAInverseLayer.roots 15) /\
  Layer5.Shared.stage a5 a6 32 4 (MLDSAInverseLayer.roots 7) /\
  Layer6.Shared.stage a6 a7 64 2 (MLDSAInverseLayer.roots 3) /\
  Layer6.output_bound a7 /\
  rp=a7 /\
  counter=W64.of_int 1).
+ wp; ecall (layer6_call a6); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 1 128 (MLDSAInverseLayer.roots 255) /\
  Layer1.Shared.stage a1 a2 2 64 (MLDSAInverseLayer.roots 127) /\
  Layer2.Shared.stage a2 a3 4 32 (MLDSAInverseLayer.roots 63) /\
  Layer3.Shared.stage a3 a4 8 16 (MLDSAInverseLayer.roots 31) /\
  Layer4.Shared.stage a4 a5 16 8 (MLDSAInverseLayer.roots 15) /\
  Layer5.Shared.stage a5 a6 32 4 (MLDSAInverseLayer.roots 7) /\
  Layer6.Shared.stage a6 a7 64 2 (MLDSAInverseLayer.roots 3) /\
  Layer7.Shared.stage a7 a8 128 1 (MLDSAInverseLayer.roots 1) /\
  Layer7.output_bound a8 /\
  rp=a8 /\
  counter=W64.of_int 0).
+ wp; ecall (layer7_call a7); skip => />.
ecall (MLDSAInverseNormalize.normalize_call a8).
skip => />.
qed.

lemma full_result_functional (ap:BArray1024.t) : input_bound ap =>
  hoare [MLDSAInverseFullView.full : rp=ap ==> exists trace, full_relation ap trace res].
proof.
move=> Hi; proc; call (full_functional ap Hi).
skip => &hr Hrp; split; first exact Hrp.
move=> _ result Hrel; by exists result.`1.
qed.
