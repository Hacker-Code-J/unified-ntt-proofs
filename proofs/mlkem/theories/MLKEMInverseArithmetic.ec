(* M20 R2 adapter: 16-bit Montgomery/Barrett arithmetic for the ML-KEM ref
   inverse NTT and base multiplication on the fresh R2Target model.
   M10 MLKEMArithmetic (unchanged) supplies the exact word semantics. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import R2Target MLKEMRefTarget MLKEMArithmetic.
import Ring.IntID IntOrder.

op red (x : int) : int = MLKEMArithmetic.SignedReductions.SREDC x.
op decode = MLKEMArithmetic.decode.
op bar = MLKEMArithmetic.barrett.

lemma fqmul_equiv :
  equiv [R2Target.M.__fqmul ~ MLKEMRefTarget.M.__fqmul : ={a, b} ==> ={res}].
proof. by proc; sim. qed.

lemma barrett_equiv :
  equiv [R2Target.M.__barrett_reduce ~ MLKEMRefTarget.M.__barrett_reduce : ={a} ==> ={res}].
proof. by proc; sim. qed.

lemma fqmul_exact (aa bb : int) :
  hoare [R2Target.M.__fqmul : W16.to_sint a = aa /\ W16.to_sint b = bb ==>
    W16.to_sint res = red (aa * bb)].
proof. by conseq fqmul_equiv (MLKEMArithmetic.target_fqmul_exact aa bb) => /#. qed.

lemma barrett_exact (aa : int) :
  hoare [R2Target.M.__barrett_reduce : W16.to_sint a = aa ==> W16.to_sint res = bar aa].
proof. by conseq barrett_equiv (MLKEMArithmetic.barrett_exact aa) => /#. qed.

lemma fqmul_lossless : islossless R2Target.M.__fqmul.
proof. by proc; islossless. qed.

lemma barrett_lossless : islossless R2Target.M.__barrett_reduce.
proof. by proc; islossless. qed.

(* Montgomery product with a twiddle in (-q,q) and |x| <= 28672. *)
lemma mul_twiddle (z : W16.t) (x : int) :
  -3329 <= W16.to_sint z < 3329 => -28672 <= x <= 28672 =>
  -3329 <= red (x * W16.to_sint z) < 3329 /\
  red (x * W16.to_sint z) %% 3329 = (x * decode z) %% 3329.
proof.
move=> Hz Hx.
have := MLKEMArithmetic.multiply_correct z x Hz Hx.
by rewrite /red /decode mulrC.
qed.

lemma signed_add16 (lo hi : W16.t) (b : int) :
  0 < b => 2 * b <= 32768 =>
  -b <= W16.to_sint lo < b => -b <= W16.to_sint hi < b =>
  W16.to_sint (hi + lo) = W16.to_sint hi + W16.to_sint lo.
proof. by move=> *; apply W16.to_sintD_small; smt(). qed.

lemma signed_sub16 (lo hi : W16.t) (b : int) :
  0 < b => 2 * b <= 32768 =>
  -b <= W16.to_sint lo < b => -b <= W16.to_sint hi < b =>
  W16.to_sint (lo - hi) = W16.to_sint lo - W16.to_sint hi.
proof. by move=> *; apply W16.to_sintB_small; smt(). qed.

(* One inverse butterfly as in _poly_invntt with coefficients in [-6658,6658):
   lo' = barrett(hi + lo), hi' = fqmul(lo - hi, z); root = decode z, half = 1. *)
lemma butterfly_contract (z lo hi m t : W16.t) :
  -3329 <= W16.to_sint z < 3329 =>
  -6658 <= W16.to_sint lo < 6658 => -6658 <= W16.to_sint hi < 6658 =>
  W16.to_sint m = bar (W16.to_sint (hi + lo)) =>
  W16.to_sint t = red (W16.to_sint (lo - hi) * W16.to_sint z) =>
  -6658 <= W16.to_sint m < 6658 /\ -6658 <= W16.to_sint t < 6658 /\
  W16.to_sint m %% 3329 = ((W16.to_sint lo + W16.to_sint hi) * 1) %% 3329 /\
  W16.to_sint t %% 3329 = ((W16.to_sint lo - W16.to_sint hi) * decode z) %% 3329.
proof.
move=> Hz Hl Hh Hm Ht.
have Ea := signed_add16 lo hi 6658 _ _ Hl Hh; first 2 done.
have Es := signed_sub16 lo hi 6658 _ _ Hl Hh; first 2 done.
have Hb := MLKEMArithmetic.barrett_range (W16.to_sint hi + W16.to_sint lo) _; first smt().
have Hbm := MLKEMArithmetic.barrett_mod (W16.to_sint hi + W16.to_sint lo).
have [Tb Tc] := mul_twiddle z (W16.to_sint lo - W16.to_sint hi) Hz _; first smt().
rewrite Hm Ea Ht Es.
split; first by move: Hb; rewrite /bar; smt().
split; first smt().
split; first by rewrite /bar Hbm mulr1 addrC.
exact Tc.
qed.

(* Final scaling constant jzetas_inv[127] = 1441, decode 1441 = 512 = R/128. *)
lemma final_decode : decode (W16.of_int 1441) = 512.
proof. by rewrite /decode /MLKEMArithmetic.decode W16.of_sintK /W16.smod /=. qed.

lemma final_scale : (128 * 512) %% 3329 = 65536 %% 3329.
proof. by done. qed.

lemma final_multiply (x : int) :
  -6658 <= x < 6658 =>
  -3329 <= red (x * 1441) < 3329 /\ red (x * 1441) %% 3329 = (x * 512) %% 3329.
proof.
move=> Hx.
have := mul_twiddle (W16.of_int 1441) x _ _.
+ by rewrite W16.of_sintK /W16.smod /=.
+ smt().
by rewrite W16.of_sintK /W16.smod /= final_decode.
qed.
