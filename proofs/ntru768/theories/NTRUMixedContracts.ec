(* Representation and bound handoffs for the mixed-radix trace. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord.
require import Array768 NTRUPlus768BasemulAlgebra.
require NTRUPlus768NTTStage1Algebra NTRUPlus768NTTRadix3Algebra.
require NTRUPlus768NTTRadix2_64Algebra NTRUPlus768NTTRadix2_32Algebra.
require NTRUPlus768NTTRadix2_16Algebra.
require NTRUPlus768GeneratedStage1 NTRUMixedRadix3.
require NTRUPlus768GeneratedRadix2_64 NTRUPlus768GeneratedRadix2_32.
require NTRUPlus768GeneratedRadix2_16 NTRUMixedRadix2_8 NTRUMixedRadix2_4.
require NTRUMixedRadix2Adapter NTRUMixedResiduePoints.
import Ring.IntID IntOrder.

op observe (a:W16.t Array768.t) (j:int) = coeff a.[j].
op centered (a:W16.t Array768.t) =
  forall j, 0<=j<768 => -1728<=observe a j<=1728.

op binary_stage (ap out:W16.t Array768.t) (width count:int) (roots:int -> int) =
  forall b, 0<=b<count => forall j, 0<=j<width =>
    -1728<=observe out (2*width*b+j)<=1728 /\
    -1728<=observe out (2*width*b+width+j)<=1728 /\
    observe out (2*width*b+j) %% 3457 =
      (observe ap (2*width*b+j)+observe ap (2*width*b+width+j)*roots b) %% 3457 /\
    observe out (2*width*b+width+j) %% 3457 =
      (observe ap (2*width*b+j)-observe ap (2*width*b+width+j)*roots b) %% 3457.

lemma binary_centered (ap out:W16.t Array768.t) (width count:int) (roots:int -> int) :
  0<width => 2*width*count=768 => binary_stage ap out width count roots =>
  centered out.
proof.
move=> Hw Hn Hstage j Hj.
have Hd : 0<2*width by smt().
have Hb : 0<=j %/ (2*width)<count by smt(divz_ge0 ltz_divLR).
have Hr : 0<=j %% (2*width)<2*width by smt(modz_ge0 ltz_pmod).
have E := divz_eq j (2*width).
case (j %% (2*width)<width) => Hside.
+ have H := Hstage (j %/ (2*width)) Hb (j %% (2*width)) _; first smt().
  smt().
have H := Hstage (j %/ (2*width)) Hb (j %% (2*width)-width) _; first smt().
smt().
qed.

lemma stage1_shape (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedStage1.generated_prefix ap out 384 =>
  NTRUPlus768NTTRadix3Algebra.stage1_output_shape out.
proof.
move=> Hprefix; rewrite /NTRUPlus768NTTRadix3Algebra.stage1_output_shape
  /NTRUPlus768NTTRadix3Proof.second_base.
move=> j Hj.
case (j<384) => Hside.
+ have H := Hprefix j _; first smt().
  by move: H; rewrite /NTRUPlus768GeneratedStage1.generated_half; smt().
have H := Hprefix (j-384) _; first smt().
by move: H; rewrite /NTRUPlus768GeneratedStage1.generated_half; smt().
qed.

lemma radix3_shape (ap out:W16.t Array768.t) :
  NTRUMixedRadix3.generated_radix3_relation ap out =>
  NTRUPlus768NTTRadix2_64Algebra.radix3_output_shape out.
proof.
move=> [H _].
by move: H; rewrite /NTRUMixedRadix3.generated_output_shape
  /NTRUPlus768NTTRadix2_64Algebra.radix3_output_shape
  /NTRUPlus768NTTRadix2_64Algebra.second_base.
qed.

lemma stage64_contract (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedRadix2_64.generated_stage ap out =>
  binary_stage ap out 64 6 NTRUMixedResiduePoints.binary_root_64.
proof.
by rewrite /NTRUPlus768GeneratedRadix2_64.generated_stage
  /NTRUPlus768GeneratedRadix2_64.generated_prefix /NTRUPlus768GeneratedRadix2_64.generated_pair
  /NTRUPlus768GeneratedRadix2_64.generated_roots
  /NTRUPlus768NTTRadix2_64Proof.block
  /binary_stage /observe /q
  /NTRUMixedResiduePoints.binary_root_64
  /NTRUMixedResiduePoints.binary_roots_64.
qed.

lemma stage64_centered (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedRadix2_64.generated_stage ap out => centered out.
proof.
move=> Hstage.
exact (binary_centered ap out 64 6 NTRUMixedResiduePoints.binary_root_64
  _ _ (stage64_contract ap out Hstage)).
qed.

lemma stage32_contract (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedRadix2_32.generated_stage ap out =>
  binary_stage ap out 32 12 NTRUMixedResiduePoints.binary_root_32.
proof.
by rewrite /NTRUPlus768GeneratedRadix2_32.generated_stage
  /NTRUPlus768GeneratedRadix2_32.generated_prefix /NTRUPlus768GeneratedRadix2_32.generated_pair
  /NTRUPlus768GeneratedRadix2_32.generated_roots
  /NTRUPlus768NTTRadix2_32Proof.block
  /binary_stage /observe /q
  /NTRUMixedResiduePoints.binary_root_32
  /NTRUMixedResiduePoints.binary_roots_32.
qed.

lemma stage32_centered (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedRadix2_32.generated_stage ap out => centered out.
proof.
move=> Hstage.
exact (binary_centered ap out 32 12 NTRUMixedResiduePoints.binary_root_32
  _ _ (stage32_contract ap out Hstage)).
qed.

lemma stage16_contract (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedRadix2_16.generated_stage ap out =>
  binary_stage ap out 16 24 NTRUMixedResiduePoints.binary_root_16.
proof.
by rewrite /NTRUPlus768GeneratedRadix2_16.generated_stage
  /NTRUPlus768GeneratedRadix2_16.generated_prefix /NTRUPlus768GeneratedRadix2_16.generated_pair
  /NTRUPlus768GeneratedRadix2_16.generated_roots
  /NTRUPlus768NTTRadix2_16Proof.block
  /binary_stage /observe /q
  /NTRUMixedResiduePoints.binary_root_16
  /NTRUMixedResiduePoints.binary_roots_16.
qed.

lemma stage16_centered (ap out:W16.t Array768.t) :
  NTRUPlus768GeneratedRadix2_16.generated_stage ap out => centered out.
proof.
move=> Hstage.
exact (binary_centered ap out 16 24 NTRUMixedResiduePoints.binary_root_16
  _ _ (stage16_contract ap out Hstage)).
qed.

lemma stage8_contract (ap out:W16.t Array768.t) :
  NTRUMixedRadix2_8.generated_stage ap out =>
  binary_stage ap out 8 48 NTRUMixedResiduePoints.binary_root_8.
proof.
by rewrite /NTRUMixedRadix2_8.generated_stage
  /NTRUMixedRadix2_8.generated_prefix /NTRUMixedRadix2_8.generated_pair
  /NTRUMixedRadix2_8.generated_roots
  /NTRUPlus768NTTRadix2_8Proof.block
  /binary_stage /observe /q
  /NTRUMixedResiduePoints.binary_root_8
  /NTRUMixedResiduePoints.binary_roots_8.
qed.

lemma stage8_centered (ap out:W16.t Array768.t) :
  NTRUMixedRadix2_8.generated_stage ap out => centered out.
proof.
move=> Hstage.
exact (binary_centered ap out 8 48 NTRUMixedResiduePoints.binary_root_8
  _ _ (stage8_contract ap out Hstage)).
qed.

lemma stage4_contract (ap out:W16.t Array768.t) :
  NTRUMixedRadix2_4.generated_stage ap out =>
  binary_stage ap out 4 96 NTRUMixedResiduePoints.binary_root_4.
proof.
by rewrite /NTRUMixedRadix2_4.generated_stage
  /NTRUMixedRadix2_4.generated_prefix /NTRUMixedRadix2_4.generated_pair
  /NTRUMixedRadix2_4.generated_roots
  /NTRUPlus768NTTRadix2_4Proof.block
  /binary_stage /observe /q
  /NTRUMixedResiduePoints.binary_root_4
  /NTRUMixedResiduePoints.binary_roots_4.
qed.

lemma stage4_centered (ap out:W16.t Array768.t) :
  NTRUMixedRadix2_4.generated_stage ap out => centered out.
proof.
move=> Hstage.
exact (binary_centered ap out 4 96 NTRUMixedResiduePoints.binary_root_4
  _ _ (stage4_contract ap out Hstage)).
qed.

lemma centered_to_step32 (ap:W16.t Array768.t) :
  centered ap => NTRUPlus768NTTRadix2_32Algebra.radix2_64_output_shape ap.
proof. by rewrite /centered /observe /NTRUPlus768NTTRadix2_32Algebra.radix2_64_output_shape. qed.

lemma centered_to_step16 (ap:W16.t Array768.t) :
  centered ap => NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap.
proof. by rewrite /centered /observe /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape. qed.

lemma centered_to_step8 (ap:W16.t Array768.t) :
  centered ap => NTRUMixedRadix2Adapter.centered_input ap.
proof. by rewrite /centered /observe /NTRUMixedRadix2Adapter.centered_input. qed.

lemma centered_to_step4 (ap:W16.t Array768.t) :
  centered ap => NTRUMixedRadix2Adapter.centered_input ap.
proof. by rewrite /centered /observe /NTRUMixedRadix2Adapter.centered_input. qed.
