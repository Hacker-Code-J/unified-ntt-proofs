(* Generated algebraic reference certificate; no source-program claim. *)
require import AllCore IntDiv List Ring.
require import PolynomialBlock.
require import StridedRemainder.
require import SplitTreeSemantics.
require import SplitTree_MLDSAData.
require import SplitTree_MLDSAPaths0_32.
require import SplitTree_MLDSAPaths32_64.
require import SplitTree_MLDSAPaths64_96.
require import SplitTree_MLDSAPaths96_128.
require import SplitTree_MLDSAPaths128_160.
require import SplitTree_MLDSAPaths160_192.
require import SplitTree_MLDSAPaths192_224.
require import SplitTree_MLDSAPaths224_256.

lemma all_paths_valid (k:int) :
  0<=k<leaf_count => path_valid q (leaf_value k) blocks (path k).
proof.
rewrite /leaf_count => Hk.
case (k<32) => H32.
+ apply (paths_0_32_valid k); smt().
case (k<64) => H64.
+ apply (paths_32_64_valid k); smt().
case (k<96) => H96.
+ apply (paths_64_96_valid k); smt().
case (k<128) => H128.
+ apply (paths_96_128_valid k); smt().
case (k<160) => H160.
+ apply (paths_128_160_valid k); smt().
case (k<192) => H192.
+ apply (paths_160_192_valid k); smt().
case (k<224) => H224.
+ apply (paths_192_224_valid k); smt().
apply (paths_224_256_valid k); smt().
qed.

lemma reference_component (a:int -> int) (k residue:int) :
  0<=k<leaf_count => 0<=residue<d =>
  reference a k residue %% q =
    component_eval a 0 blocks d residue (leaf_value k) %% q.
proof.
move=> Hk Hr; rewrite /reference.
exact (execute_component q d (leaf_value k) blocks (path k) a residue
  (all_paths_valid k Hk) Hr).
qed.

lemma reference_remainder_witness (a:int -> int) (k:int) :
  0<=k<leaf_count =>
  exists corrections, forall x,
    eval a 0 n x =
      (x^d-leaf_value k)*strided_quotient a 0 blocks d (leaf_value k) x+
        eval (fun residue => reference a k residue) 0 d x+
          q*eval corrections 0 d x.
proof.
move=> Hk.
have Hsize : n=d*blocks by rewrite /n /d /blocks.
rewrite Hsize /reference.
apply (execute_remainder_witness q d (leaf_value k) blocks (path k) a).
+ by rewrite /d.
+ by rewrite /blocks.
exact (all_paths_valid k Hk).
qed.
