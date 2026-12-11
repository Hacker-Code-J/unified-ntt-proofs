(* M20 R3 adapter: one actual inverse radix-2 butterfly advances the frozen
   pair_progress predicate; independent of the stage width. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 R3Target NTRUInverseArithmetic NTRUInverseRadix2Common.
require import NTRUPlus768BasemulProof.
require NTRUPlus768NTTRadix2_64Proof.
import Ring.IntID IntOrder.

op inv_lo (lo hi : W16.t) : W16.t =
  NTRUPlus768NTTRadix2_64Proof.barrett_reduce (truncateu16 (sigextu32 lo + sigextu32 hi)).
op inv_hi (z lo hi : W16.t) : W16.t =
  montgomery_reduce (mul_i16 z (truncateu16 (sigextu32 hi - sigextu32 lo))).

lemma concrete_step (ap a : BArray1536.t) (b0 w k : int) (z : W16.t) :
  0 <= b0 => 0 <= k < w => b0 + 2 * w <= 768 =>
  block_input ap b0 w => -3457 < W16.to_sint z < 3457 =>
  Shared.pair_progress ap a b0 w k (- decode z) =>
  Shared.pair_progress ap
    (update_pair a (b0 + k) w
      (inv_lo (BArray1536.get16 a (b0 + k)) (BArray1536.get16 a (b0 + w + k)))
      (inv_hi z (BArray1536.get16 a (b0 + k)) (BArray1536.get16 a (b0 + w + k))))
    b0 w (k + 1) (- decode z).
proof.
move=> Hb Hk Hn Hinput Hz Hprogress.
have [_ Hkeep] := Hprogress.
have E0 := Hkeep (b0 + k) _ _ _; first 3 smt().
have E1 := Hkeep (b0 + w + k) _ _ _; first 3 smt().
have Hl : -3457 <= W16.to_sint (BArray1536.get16 a (b0 + k)) < 3457.
+ have := Hinput (b0 + k) _; first smt().
  by rewrite /bounded -E0 /observe.
have Hh : -3457 <= W16.to_sint (BArray1536.get16 a (b0 + w + k)) < 3457.
+ have := Hinput (b0 + w + k) _; first smt().
  by rewrite /bounded -E1 /observe.
have Hc := inv_butterfly z (BArray1536.get16 a (b0 + k)) (BArray1536.get16 a (b0 + w + k)) Hz Hl Hh.
apply (Shared.pair_progress_step ap a _ b0 w k (- decode z)); first 3 smt().
+ exact Hprogress.
+ rewrite /Shared.pair /= /observe.
  have E : b0 + w + k = b0 + k + w by ring.
  rewrite E update_low 1:/# 1:/# 1:/# update_high 1:/# 1:/# 1:/#.
  rewrite -E /bounded /inv_lo /inv_hi.
  by move: Hc => /=.
have E : b0 + k + w = b0 + w + k by ring.
rewrite -E.
apply update_frame; smt().
qed.
