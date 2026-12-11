require import AllCore IntDiv Distr.
from Jasmin require import JWord JModel_x86.

require import Array768 WArray1536 NTRUPlus768NTTRadix3.
require import NTRUPlus768BasemulProof.

op block : int = 128.
op double_block : int = 256.
op second_base : int = 384.
op omega : W16.t = W16.of_int (-886).
op zeta2 : W16.t = W16.of_int (-682).
op zeta3 : W16.t = W16.of_int (-248).
op zeta4 : W16.t = W16.of_int (-708).
op zeta5 : W16.t = W16.of_int 682.

op radix3_mul (z a : W16.t) : W16.t =
  montgomery_reduce (mul_i16 z a).

op radix3_block
    (z1 z2 a0 a1 a2 : W16.t) : W16.t * W16.t * W16.t =
  let t1 = radix3_mul z1 a1 in
  let t2 = radix3_mul z2 a2 in
  let t3 = radix3_mul omega (t1 - t2) in
  (a0 + t1 + t2, a0 - t2 + t3, a0 - t1 - t3).

op radix3_block_at
    (p : W16.t Array768.t) (base : int) (z1 z2 : W16.t) (k : int)
    : W16.t * W16.t * W16.t =
  radix3_block z1 z2 p.[base + k] p.[base + k + block] p.[base + k + double_block].

op radix3_prefix_spec
    (p : W16.t Array768.t) (base upto : int) (z1 z2 : W16.t)
    : W16.t Array768.t =
  Array768.init (fun j =>
    if base <= j < base + upto then
      (radix3_block_at p base z1 z2 (j - base)).`1
    else if base + block <= j < base + block + upto then
      (radix3_block_at p base z1 z2 (j - base - block)).`2
    else if base + double_block <= j < base + double_block + upto then
      (radix3_block_at p base z1 z2 (j - base - double_block)).`3
    else p.[j]).

op radix3_first_spec (p : W16.t Array768.t) : W16.t Array768.t =
  radix3_prefix_spec p 0 block zeta2 zeta3.

op radix3_second_spec (p : W16.t Array768.t) : W16.t Array768.t =
  radix3_prefix_spec p second_base block zeta4 zeta5.

op radix3_spec (p : W16.t Array768.t) : W16.t Array768.t =
  radix3_second_spec (radix3_first_spec p).

lemma radix3_mul_i16_functional (a0 b0 : W16.t) :
  hoare [NTRUPlus768NTTRadix3.M.__mul_i16 :
    a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof.
  proc; auto => />.
qed.

lemma radix3_montgomery_reduce_functional (a0 : W32.t) :
  hoare [NTRUPlus768NTTRadix3.M.__montgomery_reduce :
    a = a0 ==> res = montgomery_reduce a0].
proof.
  proc; auto => />.
qed.

lemma radix3_prefix_zero
    (p : W16.t Array768.t) (base : int) (z1 z2 : W16.t) :
  0 <= base <= 768 =>
  radix3_prefix_spec p base 0 z1 z2 = p.
proof.
  move=> Hbase.
  apply Array768.tP => j Hj.
  rewrite /radix3_prefix_spec Array768.initiE 1:Hj.
  smt().
qed.

lemma radix3_prefix_curr0
    (p : W16.t Array768.t) (base upto : int) (z1 z2 : W16.t) :
  0 <= base =>
  0 <= upto < block =>
  base + double_block + upto < 768 =>
  (radix3_prefix_spec p base upto z1 z2).[base + upto] = p.[base + upto].
proof.
  move=> Hbase Hupto Hbound.
  rewrite /radix3_prefix_spec Array768.initiE 1:/#.
  smt().
qed.

lemma radix3_prefix_curr1
    (p : W16.t Array768.t) (base upto : int) (z1 z2 : W16.t) :
  0 <= base =>
  0 <= upto < block =>
  base + double_block + upto < 768 =>
  (radix3_prefix_spec p base upto z1 z2).[base + block + upto] =
    p.[base + block + upto].
proof.
  move=> Hbase Hupto Hbound.
  rewrite /radix3_prefix_spec Array768.initiE 1:/#.
  smt().
qed.

lemma radix3_prefix_curr2
    (p : W16.t Array768.t) (base upto : int) (z1 z2 : W16.t) :
  0 <= base =>
  0 <= upto < block =>
  base + double_block + upto < 768 =>
  (radix3_prefix_spec p base upto z1 z2).[base + double_block + upto] =
    p.[base + double_block + upto].
proof.
  move=> Hbase Hupto Hbound.
  rewrite /radix3_prefix_spec Array768.initiE 1:/#.
  smt().
qed.

lemma radix3_prefix_step
    (p : W16.t Array768.t) (base upto : int) (z1 z2 : W16.t) :
  0 <= base =>
  0 <= upto < block =>
  base + double_block + upto < 768 =>
  (radix3_prefix_spec p base upto z1 z2)
    .[base + upto <- (radix3_block_at p base z1 z2 upto).`1]
    .[base + block + upto <- (radix3_block_at p base z1 z2 upto).`2]
    .[base + double_block + upto <- (radix3_block_at p base z1 z2 upto).`3] =
  radix3_prefix_spec p base (upto + 1) z1 z2.
proof.
  move=> Hbase Hupto Hbound.
  apply Array768.tP => j Hj.
  rewrite /radix3_prefix_spec.
  rewrite Array768.initiE 1:Hj.
  case (j = base + upto) => [-> | Hneq0].
  + by rewrite !Array768.get_setE; smt().
  case (j = base + block + upto) => [-> | Hneq1].
  + by rewrite !Array768.get_setE; smt().
  case (j = base + double_block + upto) => [-> | Hneq2].
  + by rewrite !Array768.get_setE; smt().
  rewrite !Array768.get_setE.
  + smt().
  + smt().
  + smt().
  rewrite Array768.initiE 1:Hj.
  smt().
qed.

(* Removed whole-stage lemma: ntt_radix3_functional. *)

lemma ntt_radix3_lossless :
  islossless
    NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3.
proof.
  proc.
  while (second_base <= W64.to_uint i <= second_base + block)
        (second_base + block - W64.to_uint i); last first.
  wp.
  while (0 <= W64.to_uint i <= block) (block - W64.to_uint i); last first.
  auto => />.
  move=> i; split.
  + move=> Hlo Hhi Hzero.
    rewrite W64.ultE /= /block.
    smt().
  move=> Hnot Hlo Hhi i0 Hbase Htop Hzero.
  rewrite W64.ultE /= /block /second_base.
  smt().
  move=> *.
  inline NTRUPlus768NTTRadix3.M.__mul_i16
         NTRUPlus768NTTRadix3.M.__montgomery_reduce.
  auto => /> &hr Hi Hhigh Hloop.
  rewrite W64.ultE /= in Hloop.
  rewrite W64.to_uintD_small /= /block; smt(W64.to_uint_cmp).
  move=> *.
  inline NTRUPlus768NTTRadix3.M.__mul_i16
         NTRUPlus768NTTRadix3.M.__montgomery_reduce.
  auto => /> &hr Hbase Hhigh Hloop.
  rewrite W64.ultE /= in Hloop.
  rewrite W64.to_uintD_small /= /block /second_base;
    smt(W64.to_uint_cmp).
qed.

(* Removed whole-stage lemma: ntt_radix3_correct. *)
