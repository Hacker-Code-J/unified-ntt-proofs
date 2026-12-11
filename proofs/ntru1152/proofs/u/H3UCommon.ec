(* M22 H3 (ported by port_h3.py from M21 H2) amendment 1: helpers for the unrolled translation proofs. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3Common.

lemma zt (i : int) : 0 <= i < 288 => BArray576.get16d zETAS (2 * i) = ztab i.
proof. by move=> H; exact (ztab_eq i H). qed.

lemma ub (x : int) : 0 <= x < 4096 => W64.to_uint (W64.of_int x) = x.
proof. by move=> H; rewrite uint_small //; smt(). qed.
