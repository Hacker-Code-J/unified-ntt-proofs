(* Scalar pair/frame adapters only: no old whole-stage correctness imports. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 NTRUPlus768BasemulAlgebra.
require NTRUPlus768NTTRadix2_32Proof NTRUPlus768NTTRadix2_32Algebra.
require NTRUPlus768NTTRadix2_8Proof NTRUPlus768NTTRadix2_4Proof.

op centered_input (a:W16.t Array768.t) =
  forall j, 0<=j<768 => -1728<=coeff a.[j]<=1728.

lemma step8_pair_equals_step32 (z lo hi:W16.t) :
  NTRUPlus768NTTRadix2_8Proof.radix2_8_pair z lo hi =
  NTRUPlus768NTTRadix2_32Proof.radix2_32_pair z lo hi.
proof.
by rewrite /NTRUPlus768NTTRadix2_8Proof.radix2_8_pair
  /NTRUPlus768NTTRadix2_32Proof.radix2_32_pair
  /NTRUPlus768NTTRadix2_8Proof.radix2_8_mul
  /NTRUPlus768NTTRadix2_32Proof.radix2_32_mul
  /NTRUPlus768NTTRadix2_8Proof.barrett_reduce
  /NTRUPlus768NTTRadix2_32Proof.barrett_reduce.
qed.

lemma step4_pair_equals_step32 (z lo hi:W16.t) :
  NTRUPlus768NTTRadix2_4Proof.radix2_4_pair z lo hi =
  NTRUPlus768NTTRadix2_32Proof.radix2_32_pair z lo hi.
proof.
by rewrite /NTRUPlus768NTTRadix2_4Proof.radix2_4_pair
  /NTRUPlus768NTTRadix2_32Proof.radix2_32_pair
  /NTRUPlus768NTTRadix2_4Proof.radix2_4_mul
  /NTRUPlus768NTTRadix2_32Proof.radix2_32_mul
  /NTRUPlus768NTTRadix2_4Proof.barrett_reduce
  /NTRUPlus768NTTRadix2_32Proof.barrett_reduce.
qed.

lemma step8_pair_algebra (m:int) (z lo hi:W16.t) (root:int) :
  0<m<=5 => -m*q<=coeff lo<m*q => -m*q<=coeff hi<m*q =>
  in_qrange z => (coeff z*Rinv) %% q=root =>
  let out=NTRUPlus768NTTRadix2_8Proof.radix2_8_pair z lo hi in
    -1728<=coeff out.`1<=1728 /\ -1728<=coeff out.`2<=1728 /\
    coeff out.`1 %% q=(coeff lo+coeff hi*root) %% q /\
    coeff out.`2 %% q=(coeff lo-coeff hi*root) %% q.
proof.
move=> Hm Hl Hh Hz Hr; rewrite step8_pair_equals_step32.
exact (NTRUPlus768NTTRadix2_32Algebra.radix2_32_pair_algebra
  m z lo hi root Hm Hl Hh Hz Hr).
qed.

lemma step4_pair_algebra (m:int) (z lo hi:W16.t) (root:int) :
  0<m<=5 => -m*q<=coeff lo<m*q => -m*q<=coeff hi<m*q =>
  in_qrange z => (coeff z*Rinv) %% q=root =>
  let out=NTRUPlus768NTTRadix2_4Proof.radix2_4_pair z lo hi in
    -1728<=coeff out.`1<=1728 /\ -1728<=coeff out.`2<=1728 /\
    coeff out.`1 %% q=(coeff lo+coeff hi*root) %% q /\
    coeff out.`2 %% q=(coeff lo-coeff hi*root) %% q.
proof.
move=> Hm Hl Hh Hz Hr; rewrite step4_pair_equals_step32.
exact (NTRUPlus768NTTRadix2_32Algebra.radix2_32_pair_algebra
  m z lo hi root Hm Hl Hh Hz Hr).
qed.

lemma step8_block_spec_far (p:W16.t Array768.t) (base j:int) (z:W16.t) :
  0<=j<768 =>
  j<base \/ base+NTRUPlus768NTTRadix2_8Proof.double_block<=j =>
  (NTRUPlus768NTTRadix2_8Proof.radix2_8_block_spec p base z).[j]=p.[j].
proof.
move=> Hj Hfar.
rewrite /NTRUPlus768NTTRadix2_8Proof.radix2_8_block_spec
  /NTRUPlus768NTTRadix2_8Proof.radix2_8_prefix_spec Array768.initiE 1:Hj.
move: Hfar; rewrite /NTRUPlus768NTTRadix2_8Proof.double_block
  /NTRUPlus768NTTRadix2_8Proof.block; smt().
qed.

lemma step4_block_spec_far (p:W16.t Array768.t) (base j:int) (z:W16.t) :
  0<=j<768 =>
  j<base \/ base+NTRUPlus768NTTRadix2_4Proof.double_block<=j =>
  (NTRUPlus768NTTRadix2_4Proof.radix2_4_block_spec p base z).[j]=p.[j].
proof.
move=> Hj Hfar.
rewrite /NTRUPlus768NTTRadix2_4Proof.radix2_4_block_spec
  /NTRUPlus768NTTRadix2_4Proof.radix2_4_prefix_spec Array768.initiE 1:Hj.
move: Hfar; rewrite /NTRUPlus768NTTRadix2_4Proof.double_block
  /NTRUPlus768NTTRadix2_4Proof.block; smt().
qed.
