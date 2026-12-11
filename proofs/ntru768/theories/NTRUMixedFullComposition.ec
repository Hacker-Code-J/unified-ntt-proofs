(* Sequential composition of newly checked stages in the pruned context. *)
require import AllCore List.
from Jasmin require import JWord.
require import Array768 NTRUMixedFullView NTRUMixedContracts.
require NTRUPlus768NTTStage1Algebra NTRUPlus768NTTStage1Proof.
require NTRUPlus768NTTRadix3Algebra NTRUPlus768NTTRadix3Proof.
require NTRUPlus768NTTRadix2_64Algebra.
require NTRUPlus768GeneratedStage1 NTRUMixedRadix3.
require NTRUPlus768GeneratedRadix2_64 NTRUPlus768GeneratedRadix2_32.
require NTRUPlus768GeneratedRadix2_16 NTRUMixedRadix2_8 NTRUMixedRadix2_4.

op full_relation (ap:W16.t Array768.t) (trace:W16.t Array768.t list)
    (out:W16.t Array768.t) =
  size trace=8 /\ nth witness trace 0=ap /\ nth witness trace 7=out /\
  NTRUPlus768GeneratedStage1.generated_prefix ap (nth witness trace 1) 384 /\
  NTRUMixedRadix3.generated_radix3_relation (nth witness trace 1) (nth witness trace 2) /\
  NTRUPlus768GeneratedRadix2_64.generated_stage (nth witness trace 2) (nth witness trace 3) /\
  NTRUPlus768GeneratedRadix2_32.generated_stage (nth witness trace 3) (nth witness trace 4) /\
  NTRUPlus768GeneratedRadix2_16.generated_stage (nth witness trace 4) (nth witness trace 5) /\
  NTRUMixedRadix2_8.generated_stage (nth witness trace 5) (nth witness trace 6) /\
  NTRUMixedRadix2_4.generated_stage (nth witness trace 6) out /\
  NTRUMixedContracts.centered out.

lemma stage1_call (rp0 ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTStage1.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 :
    rp=rp0 /\ ap=ap0 /\ NTRUPlus768NTTStage1Algebra.input_qrange ap0 ==>
    NTRUPlus768GeneratedStage1.generated_prefix ap0 res 384 /\
    NTRUPlus768NTTRadix3Algebra.stage1_output_shape res].
proof.
case (NTRUPlus768NTTStage1Algebra.input_qrange ap0) => Hi;
  last by exfalso => /#.
conseq (NTRUPlus768GeneratedStage1.generated_stage1_functional rp0 ap0 Hi) => />;
smt(NTRUMixedContracts.stage1_shape).
qed.

lemma radix3_call (ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
    rp=ap0 /\ NTRUPlus768NTTRadix3Algebra.stage1_output_shape ap0 ==>
    NTRUMixedRadix3.generated_radix3_relation ap0 res /\
    NTRUPlus768NTTRadix2_64Algebra.radix3_output_shape res].
proof.
case (NTRUPlus768NTTRadix3Algebra.stage1_output_shape ap0) => Hi;
  last by exfalso => /#.
have H : hoare [NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
  rp=ap0 ==> NTRUMixedRadix3.generated_radix3_relation ap0 res].
+ by conseq (NTRUMixedRadix3.generated_radix3_total ap0 Hi).
conseq H => />;
smt(NTRUMixedContracts.radix3_shape).
qed.

lemma stage64_call (ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix2_64.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 :
    rp=ap0 /\ NTRUPlus768NTTRadix2_64Algebra.radix3_output_shape ap0 ==>
    NTRUPlus768GeneratedRadix2_64.generated_stage ap0 res /\
    NTRUMixedContracts.centered res].
proof.
case (NTRUPlus768NTTRadix2_64Algebra.radix3_output_shape ap0) => Hi;
  last by exfalso => /#.
conseq (NTRUPlus768GeneratedRadix2_64.generated_stage_functional ap0 Hi) => />;
smt(NTRUMixedContracts.stage64_centered).
qed.

lemma stage32_call (ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 :
    rp=ap0 /\ NTRUMixedContracts.centered ap0 ==>
    NTRUPlus768GeneratedRadix2_32.generated_stage ap0 res /\ NTRUMixedContracts.centered res].
proof.
case (NTRUMixedContracts.centered ap0) => Hc; last by exfalso => /#.
have Hi := NTRUMixedContracts.centered_to_step32 ap0 Hc.
conseq (NTRUPlus768GeneratedRadix2_32.generated_stage_functional ap0 Hi) => />;
smt(NTRUMixedContracts.stage32_centered).
qed.

lemma stage16_call (ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 :
    rp=ap0 /\ NTRUMixedContracts.centered ap0 ==>
    NTRUPlus768GeneratedRadix2_16.generated_stage ap0 res /\ NTRUMixedContracts.centered res].
proof.
case (NTRUMixedContracts.centered ap0) => Hc; last by exfalso => /#.
have Hi := NTRUMixedContracts.centered_to_step16 ap0 Hc.
conseq (NTRUPlus768GeneratedRadix2_16.generated_stage_functional ap0 Hi) => />;
smt(NTRUMixedContracts.stage16_centered).
qed.

lemma stage8_call (ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 :
    rp=ap0 /\ NTRUMixedContracts.centered ap0 ==>
    NTRUMixedRadix2_8.generated_stage ap0 res /\ NTRUMixedContracts.centered res].
proof.
case (NTRUMixedContracts.centered ap0) => Hc; last by exfalso => /#.
have Hi := NTRUMixedContracts.centered_to_step8 ap0 Hc.
conseq (NTRUMixedRadix2_8.generated_stage_functional ap0 Hi) => />;
smt(NTRUMixedContracts.stage8_centered).
qed.

lemma stage4_call (ap0:W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 :
    rp=ap0 /\ NTRUMixedContracts.centered ap0 ==>
    NTRUMixedRadix2_4.generated_stage ap0 res /\ NTRUMixedContracts.centered res].
proof.
case (NTRUMixedContracts.centered ap0) => Hc; last by exfalso => /#.
have Hi := NTRUMixedContracts.centered_to_step4 ap0 Hc.
conseq (NTRUMixedRadix2_4.generated_stage_functional ap0 Hi) => />;
smt(NTRUMixedContracts.stage4_centered).
qed.

lemma full_functional (rp0 ap0:W16.t Array768.t) :
  NTRUPlus768NTTStage1Algebra.input_qrange ap0 =>
  hoare [NTRUMixedFullView.full_trace : rp=rp0 /\ ap=ap0 ==>
    full_relation ap0 res.`1 res.`2].
proof.
move=> Hi; proc.
seq 2 : (ap=ap0 /\
  NTRUPlus768GeneratedStage1.generated_prefix ap0 a1 384 /\
  NTRUPlus768NTTRadix3Algebra.stage1_output_shape a1 /\ rp=a1).
+ wp; call (stage1_call rp0 ap0); auto => />.
seq 2 : (ap=ap0 /\
  NTRUPlus768GeneratedStage1.generated_prefix ap0 a1 384 /\
  NTRUMixedRadix3.generated_radix3_relation a1 a2 /\
  NTRUPlus768NTTRadix2_64Algebra.radix3_output_shape a2 /\ rp=a2).
+ wp; ecall (radix3_call a1); skip => />.
seq 2 : (ap=ap0 /\
  NTRUPlus768GeneratedStage1.generated_prefix ap0 a1 384 /\
  NTRUMixedRadix3.generated_radix3_relation a1 a2 /\
  NTRUPlus768GeneratedRadix2_64.generated_stage a2 a3 /\
  NTRUMixedContracts.centered a3 /\ rp=a3).
+ wp; ecall (stage64_call a2); skip => />.
seq 2 : (ap=ap0 /\
  NTRUPlus768GeneratedStage1.generated_prefix ap0 a1 384 /\
  NTRUMixedRadix3.generated_radix3_relation a1 a2 /\
  NTRUPlus768GeneratedRadix2_64.generated_stage a2 a3 /\
  NTRUPlus768GeneratedRadix2_32.generated_stage a3 a4 /\
  NTRUMixedContracts.centered a4 /\ rp=a4).
+ wp; ecall (stage32_call a3); skip => />.
seq 2 : (ap=ap0 /\
  NTRUPlus768GeneratedStage1.generated_prefix ap0 a1 384 /\
  NTRUMixedRadix3.generated_radix3_relation a1 a2 /\
  NTRUPlus768GeneratedRadix2_64.generated_stage a2 a3 /\
  NTRUPlus768GeneratedRadix2_32.generated_stage a3 a4 /\
  NTRUPlus768GeneratedRadix2_16.generated_stage a4 a5 /\
  NTRUMixedContracts.centered a5 /\ rp=a5).
+ wp; ecall (stage16_call a4); skip => />.
seq 2 : (ap=ap0 /\
  NTRUPlus768GeneratedStage1.generated_prefix ap0 a1 384 /\
  NTRUMixedRadix3.generated_radix3_relation a1 a2 /\
  NTRUPlus768GeneratedRadix2_64.generated_stage a2 a3 /\
  NTRUPlus768GeneratedRadix2_32.generated_stage a3 a4 /\
  NTRUPlus768GeneratedRadix2_16.generated_stage a4 a5 /\
  NTRUMixedRadix2_8.generated_stage a5 a6 /\
  NTRUMixedContracts.centered a6 /\ rp=a6).
+ wp; ecall (stage8_call a5); skip => />.
ecall (stage4_call a6).
skip => />.
smt().
qed.

lemma full_lossless : islossless NTRUMixedFullView.full_trace.
proof.
proc.
call NTRUMixedRadix2_4.generated_stage_lossless.
wp; call NTRUMixedRadix2_8.generated_stage_lossless.
wp; call NTRUPlus768GeneratedRadix2_16.generated_stage_lossless.
wp; call NTRUPlus768GeneratedRadix2_32.generated_stage_lossless.
wp; call NTRUPlus768GeneratedRadix2_64.generated_stage_lossless.
wp; call NTRUPlus768NTTRadix3Proof.ntt_radix3_lossless.
wp; call NTRUPlus768NTTStage1Proof.ntt_stage1_lossless.
auto.
qed.

lemma full_total (rp0 ap0:W16.t Array768.t) :
  NTRUPlus768NTTStage1Algebra.input_qrange ap0 =>
  phoare [NTRUMixedFullView.full_trace : rp=rp0 /\ ap=ap0 ==>
    full_relation ap0 res.`1 res.`2] = 1%r.
proof.
move=> Hi.
by conseq full_lossless (full_functional rp0 ap0 Hi).
qed.

lemma full_result_total (rp0 ap0:W16.t Array768.t) :
  NTRUPlus768NTTStage1Algebra.input_qrange ap0 =>
  phoare [NTRUMixedFullView.full : rp=rp0 /\ ap=ap0 ==>
    exists trace, full_relation ap0 trace res] = 1%r.
proof.
move=> Hi; proc.
call (full_total rp0 ap0 Hi).
skip => &hr [Hrp Hap]; split; first by split.
move=> _ result Hrelation.
by exists result.`1.
qed.

lemma full_result_lossless : islossless NTRUMixedFullView.full.
proof. proc; call full_lossless; auto. qed.
