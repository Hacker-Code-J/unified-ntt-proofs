(* M21 H2 amendment 1: helpers for the unrolled translation proofs. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2Common.

lemma zt (i : int) : 0 <= i < 288 => BArray576.get16d zETAS (2 * i) = ztab i.
proof. by move=> H; exact (ztab_eq i H). qed.

lemma ub (x : int) : 0 <= x < 4096 => W64.to_uint (W64.of_int x) = x.
proof. by move=> H; rewrite uint_small //; smt(). qed.
