(* Scalar arithmetic adapter for the byte-exact ML-DSA reference extraction.
   Only the existing generic integer Montgomery theory is imported. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Montgomery MLDSARefTarget.
import Ring.IntID IntOrder.

op q : int = 8380417.
lemma qE : q = 8380417 by rewrite /q.

clone import SignedReductions with
  op k <- 32,
  op q <- q,
  op qinv <- 58728449,
  op Rinv <- 8265825
  proof gt2_k by done
  proof q_bnd by (rewrite /R qE => />)
  proof q_odd1 by (rewrite qE => />)
  proof q_odd2 by (rewrite qE => />)
  proof qqinv by (rewrite /R qE => />)
  proof Rinv_gt0 by (auto => />)
  proof RRinv by (rewrite /R qE => />)
  proof qinv_bnd by (rewrite /R => />).

op decode (z:W32.t) : int = (W32.to_sint z * 8265825) %% 8380417.

lemma smod_W32 a :
  smod a W32.modulus = W32.smod (a %% W32.modulus).
proof. by rewrite smodE /W32.smod /=. qed.

lemma smod_W64 a :
  smod a W64.modulus = W64.smod (a %% W64.modulus).
proof. by rewrite smodE /W64.smod /=. qed.

lemma signed_product (a b:W32.t) :
  W64.to_sint (sigextu64 a * sigextu64 b) = W32.to_sint a * W32.to_sint b.
proof.
have Ha := W32.to_sint_cmp a.
have Hb := W32.to_sint_cmp b.
rewrite /sigextu64 W64.of_intM W64.of_sintK -smod_W64.
apply smod_small; first done.
move: Ha Hb; simplify; smt().
qed.

lemma word64_signed (a:W64.t) : W64.of_int (W64.to_sint a) = a.
proof.
apply (can_inj _ _ W64.to_uintK).
rewrite W64.of_uintK W64.to_sintE /W64.smod /=.
have Ha := W64.to_uint_cmp a.
case (9223372036854775808 <= W64.to_uint a) => Hsign.
+ rewrite (_ : W64.to_uint a - 18446744073709551616 =
    W64.to_uint a + (-1)*18446744073709551616) 1:/# modzMDr.
  exact (W64.to_uint_mod a).
exact (W64.to_uint_mod a).
qed.

lemma truncate_of_int (x:int) : truncateu32 (W64.of_int x) = W32.of_int x.
proof.
apply (can_inj _ _ W32.to_uintK).
rewrite /truncateu32 !W32.of_uintK W64.of_uintK modz_dvd //=.
qed.

lemma truncate_signed (a:W64.t) : truncateu32 a = W32.of_int (W64.to_sint a).
proof. by rewrite -{1}(word64_signed a) truncate_of_int. qed.

lemma low_product (a:W64.t) :
  truncateu32 (sigextu64 (truncateu32 a) * W64.of_int 58728449) =
  W32.of_int (W64.to_sint a * 58728449).
proof.
rewrite /sigextu64 W64.of_intM truncate_of_int truncate_signed.
apply (can_inj _ _ W32.to_uintK).
rewrite !W32.of_uintK W32.of_sintK -smod_W32.
rewrite -(modzMml (smod (W64.to_sint a) W32.modulus) 58728449 W32.modulus)
  smod_congr modzMml.
done.
qed.

lemma truncate_shift32 (a:W64.t) :
  truncateu32 (a `>>` W8.of_int 32) = W32.of_int (W64.to_sint a %/ 4294967296).
proof.
rewrite /truncateu32 /(`>>`) W8.of_uintK /= W64.to_uint_shr 1:// /=.
apply (can_inj _ _ W32.to_uintK).
rewrite !W32.of_uintK W64.to_sintE /W64.smod /=.
have Ha := W64.to_uint_cmp a.
case (9223372036854775808 <= W64.to_uint a) => Hsign; last done.
rewrite divzDr 1:// /=.
smt(modzMDr).
qed.

lemma target_reduce_exact (aint:int) :
  hoare [MLDSARefTarget.M.__montgomery_reduce :
    W64.to_sint a=aint ==> W32.to_sint res=SignedReductions.SREDC aint].
proof.
proc; wp; skip => &hr <-.
rewrite low_product /sigextu64 W64.of_intM.
rewrite -{2}(word64_signed a{hr}) W64.of_intD' truncate_shift32.
rewrite W32.of_sintK -smod_W32 W64.of_sintK -smod_W64.
rewrite W32.of_sintK -smod_W32.
rewrite /SignedReductions.SREDC /SignedReductions.R /=.
rewrite smod_div smod_sq.
have E : smod (W64.to_sint a{hr} * 58728449) 4294967296 * -8380417 +
    W64.to_sint a{hr} =
    W64.to_sint a{hr} - smod (W64.to_sint a{hr} * 58728449) 4294967296 * 8380417 by ring.
by rewrite E.
qed.

lemma target_reduce_lossless : islossless MLDSARefTarget.M.__montgomery_reduce.
proof. proc; islossless. qed.

lemma multiply_correct (z:W32.t) (x:int) :
  -8380417 <= W32.to_sint z < 8380417 =>
  -134217728 <= x < 134217728 =>
  -8380417 <= SignedReductions.SREDC (W32.to_sint z*x) < 8380417 /\
  SignedReductions.SREDC (W32.to_sint z*x) %% 8380417 = (x*decode z) %% 8380417.
proof.
move=> Hz Hx.
have Hzabs : `|W32.to_sint z| <= 8380417 by rewrite ler_norml; smt().
have Hxabs : `|x| <= 134217728 by rewrite ler_norml; smt().
have Hprod : `|W32.to_sint z*x| <= 8380417*134217728.
+ rewrite normrM; apply ler_pmul; smt(normr_ge0).
have Hrange : -2147483648*8380417 <= W32.to_sint z*x < 2147483648*8380417
  by move: Hprod; rewrite ler_norml; smt().
have [Hb Hc] := SignedReductions.SREDCp_corr (W32.to_sint z*x) _ Hrange;
  first by rewrite /q /SignedReductions.R /=.
split; first exact Hb.
rewrite Hc (_ : W32.to_sint z*x*8265825=x*(W32.to_sint z*8265825)) 1:/#.
by rewrite /decode -modzMmr.
qed.

