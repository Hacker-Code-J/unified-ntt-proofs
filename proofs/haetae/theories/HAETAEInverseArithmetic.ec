(* M20 R1 adapter: signed Montgomery arithmetic for the HAETAE inverse NTT and
   pointwise multiplication on the freshly extracted HpolyProductTarget model.
   The imported Fq/Montgomery support is the same as in M05-M08; no inverse
   transform, product or new arithmetic axiom is introduced here. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import HpolyProductTarget Hpoly_extract Fq.
import Ring.IntID IntOrder.

op q : int = 64513.
op red (x : int) : int = Fq.SignedReductions.SREDC x.
op decode (z : W32.t) : int = (W32.to_sint z * 50386) %% q.

lemma fqmul_equiv :
  equiv [HpolyProductTarget.M.__fqmul ~ Hpoly_extract.M.__fqmul : ={a,b} ==> ={res}].
proof.
proc.
inline HpolyProductTarget.M.__montgomery_reduce Hpoly_extract.M.__montgomery_reduce.
sim.
qed.

lemma fqmul_exact (aa bb : int) :
  hoare [HpolyProductTarget.M.__fqmul :
    W32.to_sint a = aa /\ W32.to_sint b = bb ==> W32.to_sint res = red (aa * bb)].
proof. by conseq fqmul_equiv (Fq.fqmul_corr_h aa bb) => /#. qed.

lemma fqmul_lossless : islossless HpolyProductTarget.M.__fqmul.
proof. proc; inline *; auto. qed.

lemma fqmul_total (aa bb : int) :
  phoare [HpolyProductTarget.M.__fqmul :
    W32.to_sint a = aa /\ W32.to_sint b = bb ==> W32.to_sint res = red (aa * bb)] = 1%r.
proof. by conseq fqmul_lossless (fqmul_exact aa bb). qed.

(* Montgomery product with one factor below q in magnitude and the other any
   value strictly inside the signed 32-bit range. *)
lemma multiply_correct_wide (z x : int) :
  -q < z < q => -2147483648 < x < 2147483648 =>
  -q <= red (z * x) < q /\ red (z * x) %% q = (x * ((z * 50386) %% q)) %% q.
proof.
move=> Hz Hx.
have Hzabs : `|z| <= 64512 by rewrite ler_norml; smt().
have Hxabs : `|x| <= 2147483647 by rewrite ler_norml; smt().
have Hprod : `|z * x| <= 64512 * 2147483647.
+ rewrite normrM; apply ler_pmul; smt(normr_ge0).
have Hrange : -(2^32 %/ 2) * Fq.q <= z * x < 2^32 %/ 2 * Fq.q.
+ move: Hprod; rewrite ler_norml /Fq.q /=; smt().
have [Hb Hc] := Fq.SignedReductions.SREDCp_corr (z * x) _ _.
+ by rewrite /Fq.q /Fq.SignedReductions.R /=.
+ by move: Hrange; rewrite /Fq.SignedReductions.R.
split; first by move: Hb; rewrite /red /Fq.q /q.
rewrite /red Hc /Fq.q (_ : z * x * 50386 = x * (z * 50386)) 1:/#.
by rewrite -modzMmr /q.
qed.

lemma signed_sum (bound : int) (lo hi : W32.t) :
  0 < bound => 2 * bound <= 2147483648 =>
  -bound <= W32.to_sint lo < bound => -bound <= W32.to_sint hi < bound =>
  W32.to_sint (lo + hi) = W32.to_sint lo + W32.to_sint hi.
proof. by move=> Hb Hm Hl Hh; apply W32.to_sintD_small; smt(). qed.

lemma signed_diff (bound : int) (lo hi : W32.t) :
  0 < bound => 2 * bound <= 2147483648 =>
  -bound <= W32.to_sint lo < bound => -bound <= W32.to_sint hi < bound =>
  W32.to_sint (lo - hi) = W32.to_sint lo - W32.to_sint hi.
proof. by move=> Hb Hm Hl Hh; apply W32.to_sintB_small; smt(). qed.

(* One inverse (Gentleman-Sande) butterfly exactly as in _poly_invntt:
   lo' = lo + hi, hi' = fqmul(z, lo - hi). Root = decode z, half = 1. *)
lemma butterfly_contract (bound : int) (z lo hi t : W32.t) :
  q <= bound => 2 * bound <= 2147483648 =>
  -q < W32.to_sint z < q =>
  -bound <= W32.to_sint lo < bound => -bound <= W32.to_sint hi < bound =>
  W32.to_sint t = red (W32.to_sint z * W32.to_sint (lo - hi)) =>
  -2 * bound <= W32.to_sint (lo + hi) < 2 * bound /\
  -2 * bound <= W32.to_sint t < 2 * bound /\
  W32.to_sint (lo + hi) %% q = ((W32.to_sint lo + W32.to_sint hi) * 1) %% q /\
  W32.to_sint t %% q = ((W32.to_sint lo - W32.to_sint hi) * decode z) %% q.
proof.
move=> Hq Hm Hz Hl Hh Ht.
have Ed := signed_diff bound lo hi _ Hm Hl Hh; first smt().
have Es := signed_sum bound lo hi _ Hm Hl Hh; first smt().
have [Tb Tc] := multiply_correct_wide (W32.to_sint z)
  (W32.to_sint lo - W32.to_sint hi) Hz _; first smt().
rewrite Es Ht Ed.
split; first smt().
split; first smt().
split; first by rewrite mulr1.
by rewrite Tc /decode.
qed.

(* Final scaling constant f = jzetas_inv[255] = -29720 = mont^2/256. *)
lemma final_decode : decode (W32.of_int (-29720)) = 3836.
proof. by rewrite /decode W32.of_sintK /= /q. qed.

lemma final_scale : (256 * 3836) %% q = 4294967296 %% q.
proof. by rewrite /q. qed.

lemma final_multiply_correct (x : int) :
  -2147483648 < x < 2147483648 =>
  -q <= red ((-29720) * x) < q /\ red ((-29720) * x) %% q = (x * 3836) %% q.
proof.
move=> Hx.
have [Hb Hc] := multiply_correct_wide (-29720) x _ Hx; first by rewrite /q.
split; first exact Hb.
by rewrite Hc /q.
qed.

(* Pointwise product: one Montgomery multiplication, scale R^-1. *)
lemma pointwise_correct (a b : int) :
  -q < a < q => -2147483648 < b < 2147483648 =>
  -q <= red (a * b) < q /\ red (a * b) %% q = (a * b * 50386) %% q.
proof.
move=> Ha Hb.
have [Tb Tc] := multiply_correct_wide a b Ha Hb.
split; first exact Tb.
rewrite Tc (_ : a * b * 50386 = b * (a * 50386)) 1:/#.
by rewrite modzMmr.
qed.
