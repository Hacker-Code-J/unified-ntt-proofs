require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 NTRUPlus768BasemulAlgebra.
require NTRUPlus768NTTRadix2_16Proof.
require NTRUPlus768NTTRadix2_32Proof NTRUPlus768NTTRadix2_32Algebra.

(* An explicit interface adapter for the held-out stage.  Only arithmetic
   and block-frame definitions are used; no whole-stage correctness result. *)
lemma step16_pair_equals_step32 (z lo hi : W16.t) :
  NTRUPlus768NTTRadix2_16Proof.radix2_16_pair z lo hi =
  NTRUPlus768NTTRadix2_32Proof.radix2_32_pair z lo hi.
proof.
  by rewrite /NTRUPlus768NTTRadix2_16Proof.radix2_16_pair
    /NTRUPlus768NTTRadix2_32Proof.radix2_32_pair
    /NTRUPlus768NTTRadix2_16Proof.radix2_16_mul
    /NTRUPlus768NTTRadix2_32Proof.radix2_32_mul
    /NTRUPlus768NTTRadix2_16Proof.barrett_reduce
    /NTRUPlus768NTTRadix2_32Proof.barrett_reduce.
qed.

lemma step16_pair_algebra (m : int) (z lo hi : W16.t) (root : int) :
  0 < m <= 5 =>
  -m * q <= coeff lo < m * q =>
  -m * q <= coeff hi < m * q =>
  in_qrange z => (coeff z * Rinv) %% q = root =>
  let out = NTRUPlus768NTTRadix2_16Proof.radix2_16_pair z lo hi in
    -1728 <= coeff out.`1 <= 1728 /\
    -1728 <= coeff out.`2 <= 1728 /\
    coeff out.`1 %% q = (coeff lo + coeff hi * root) %% q /\
    coeff out.`2 %% q = (coeff lo - coeff hi * root) %% q.
proof.
  move=> Hm Hlo Hhi Hz Hr.
  rewrite step16_pair_equals_step32.
  exact (NTRUPlus768NTTRadix2_32Algebra.radix2_32_pair_algebra
    m z lo hi root Hm Hlo Hhi Hz Hr).
qed.

lemma step16_block_spec_far
    (p : W16.t Array768.t) (base j : int) (z : W16.t) :
  0 <= j < 768 =>
  j < base \/ base + NTRUPlus768NTTRadix2_16Proof.double_block <= j =>
  (NTRUPlus768NTTRadix2_16Proof.radix2_16_block_spec p base z).[j] = p.[j].
proof.
  move=> Hj Hfar.
  rewrite /NTRUPlus768NTTRadix2_16Proof.radix2_16_block_spec
    /NTRUPlus768NTTRadix2_16Proof.radix2_16_prefix_spec Array768.initiE 1:Hj.
  move: Hfar; rewrite /NTRUPlus768NTTRadix2_16Proof.double_block
    /NTRUPlus768NTTRadix2_16Proof.block; smt().
qed.
