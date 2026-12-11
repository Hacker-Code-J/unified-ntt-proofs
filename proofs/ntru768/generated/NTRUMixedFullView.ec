(* Verification snapshots of the seven actual standalone stage calls. *)
require import AllCore List.
from Jasmin require import JWord.
require import Array768 NTRUPlus768NTTStage1 NTRUPlus768NTTRadix3.
require import NTRUPlus768NTTRadix2_64 NTRUPlus768NTTRadix2_32.
require import NTRUPlus768NTTRadix2_16 NTRUPlus768NTTRadix2_8 NTRUPlus768NTTRadix2_4.

module NTRUMixedFullView = {
  proc full_trace(rp ap:W16.t Array768.t) : W16.t Array768.t list * W16.t Array768.t = {
    var a1,a2,a3,a4,a5,a6:W16.t Array768.t;
    rp <@ NTRUPlus768NTTStage1.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1(rp,ap);
    a1 <- rp;
    rp <@ NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3(rp);
    a2 <- rp;
    rp <@ NTRUPlus768NTTRadix2_64.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64(rp);
    a3 <- rp;
    rp <@ NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32(rp);
    a4 <- rp;
    rp <@ NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16(rp);
    a5 <- rp;
    rp <@ NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8(rp);
    a6 <- rp;
    rp <@ NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4(rp);
    return ([ap;a1;a2;a3;a4;a5;a6;rp],rp);
  }
  proc full(rp ap:W16.t Array768.t) : W16.t Array768.t = {
    var trace:W16.t Array768.t list;
    (trace,rp) <@ full_trace(rp,ap);
    return rp;
  }
}.
