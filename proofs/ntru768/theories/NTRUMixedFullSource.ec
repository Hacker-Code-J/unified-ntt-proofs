(* Source-call equivalences rechecked from the actual extracted procedures.
   These do not import the original whole-transform proof or its postcondition. *)
require import AllCore List.
from Jasmin require import JWord.
require import Array768 NTRUPlus768NTT NTRUMixedFullView.
require import NTRUPlus768NTTStage1 NTRUPlus768NTTRadix3.
require import NTRUPlus768NTTRadix2_64 NTRUPlus768NTTRadix2_32.
require import NTRUPlus768NTTRadix2_16 NTRUPlus768NTTRadix2_8 NTRUPlus768NTTRadix2_4.

lemma stage1_source_equiv :
  equiv [NTRUPlus768NTT.M.stage1__jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 ~
    NTRUPlus768NTTStage1.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 :
    ={rp,ap} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma radix3_source_equiv :
  equiv [NTRUPlus768NTT.M.radix3__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 ~
    NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
    ={rp} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma radix2_64_source_equiv :
  equiv [NTRUPlus768NTT.M.radix2_64__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 ~
    NTRUPlus768NTTRadix2_64.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 :
    ={rp} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma radix2_32_source_equiv :
  equiv [NTRUPlus768NTT.M.radix2_32__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 ~
    NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 :
    ={rp} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma radix2_16_source_equiv :
  equiv [NTRUPlus768NTT.M.radix2_16__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 ~
    NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 :
    ={rp} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma radix2_8_source_equiv :
  equiv [NTRUPlus768NTT.M.radix2_8__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 ~
    NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 :
    ={rp} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma radix2_4_source_equiv :
  equiv [NTRUPlus768NTT.M.radix2_4__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 ~
    NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 :
    ={rp} ==> ={res}].
proof. by proc; inline *; sim. qed.

lemma actual_ntt_full_equiv :
  equiv [NTRUPlus768NTT.M.jade_ntruplus_ntruplus768_amd64_ref_ntt ~ NTRUMixedFullView.full :
    ={rp,ap} ==> ={res}].
proof.
proc; inline {2} NTRUMixedFullView.full_trace.
wp; call radix2_4_source_equiv.
wp; call radix2_8_source_equiv.
wp; call radix2_16_source_equiv.
wp; call radix2_32_source_equiv.
wp; call radix2_64_source_equiv.
wp; call radix3_source_equiv.
wp; call stage1_source_equiv.
by auto.
qed.
