(* M20 R3 adapter: 16-bit Montgomery/Barrett arithmetic for the NTRU+768 ref
   inverse NTT on the fresh R3Target model. The word-level semantics are the
   M11 NTRU+ support lemmas (unchanged), connected by procedure-level identity. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import R3Target PolynomialBlock.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require NTRUPlus768NTTRadix2_64Proof NTRUPlus768NTTRadix2_64Algebra.
import Ring.IntID IntOrder.

op decode (z : W16.t) : int = (W16.to_sint z * 2775) %% 3457.

lemma radix2_4_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_4____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma radix2_4_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Radix2_4____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma radix2_4_barrett (a0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_4____barrett_reduce : a = a0 ==> res = NTRUPlus768NTTRadix2_64Proof.barrett_reduce a0].
proof. by proc; auto. qed.

lemma radix2_8_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_8____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma radix2_8_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Radix2_8____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma radix2_8_barrett (a0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_8____barrett_reduce : a = a0 ==> res = NTRUPlus768NTTRadix2_64Proof.barrett_reduce a0].
proof. by proc; auto. qed.

lemma radix2_16_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_16____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma radix2_16_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Radix2_16____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma radix2_16_barrett (a0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_16____barrett_reduce : a = a0 ==> res = NTRUPlus768NTTRadix2_64Proof.barrett_reduce a0].
proof. by proc; auto. qed.

lemma radix2_32_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_32____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma radix2_32_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Radix2_32____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma radix2_32_barrett (a0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_32____barrett_reduce : a = a0 ==> res = NTRUPlus768NTTRadix2_64Proof.barrett_reduce a0].
proof. by proc; auto. qed.

lemma radix2_64_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_64____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma radix2_64_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Radix2_64____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma radix2_64_barrett (a0 : W16.t) :
  hoare [R3Target.M.inv__Radix2_64____barrett_reduce : a = a0 ==> res = NTRUPlus768NTTRadix2_64Proof.barrett_reduce a0].
proof. by proc; auto. qed.

lemma radix3_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Radix3____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma radix3_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Radix3____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma final_mul_i16 (a0 b0 : W16.t) :
  hoare [R3Target.M.inv__Final____mul_i16 : a = a0 /\ b = b0 ==> res = mul_i16 a0 b0].
proof. by proc; auto. qed.

lemma final_montgomery (a0 : W32.t) :
  hoare [R3Target.M.inv__Final____montgomery_reduce : a = a0 ==> res = montgomery_reduce a0].
proof. by proc; auto. qed.

lemma mont_mul (z x : W16.t) :
  -32768 * 3457 <= W16.to_sint z * W16.to_sint x < 32768 * 3457 =>
  -3457 <= W16.to_sint (montgomery_reduce (mul_i16 z x)) < 3457 /\
  W16.to_sint (montgomery_reduce (mul_i16 z x)) %% 3457 =
    (W16.to_sint z * W16.to_sint x * 2775) %% 3457.
proof.
move=> H.
have E : mul_i16 z x = W32.of_int (W16.to_sint z * W16.to_sint x).
+ by rewrite /mul_i16 !sigextu32E W32.of_intM.
have := montgomery_reduce_of_int (W16.to_sint z * W16.to_sint x) _.
+ by rewrite /R /q /=; move: H; smt().
by rewrite -E /coeff /q /Rinv.
qed.

lemma inv_butterfly (z lo hi : W16.t) :
  -3457 < W16.to_sint z < 3457 =>
  -3457 <= W16.to_sint lo < 3457 => -3457 <= W16.to_sint hi < 3457 =>
  let s = NTRUPlus768NTTRadix2_64Proof.barrett_reduce (truncateu16 (sigextu32 lo + sigextu32 hi)) in
  let p = montgomery_reduce (mul_i16 z (truncateu16 (sigextu32 hi - sigextu32 lo))) in
  -3457 <= W16.to_sint s < 3457 /\ -3457 <= W16.to_sint p < 3457 /\
  W16.to_sint s %% 3457 = ((W16.to_sint lo + W16.to_sint hi) * 1) %% 3457 /\
  W16.to_sint p %% 3457 = ((W16.to_sint lo - W16.to_sint hi) * (- decode z)) %% 3457.
proof.
move=> Hz Hl Hh /=.
rewrite NTRUPlus768NTTRadix2_64Proof.radix2_64_truncate_sigext_add
        NTRUPlus768NTTRadix2_64Proof.radix2_64_truncate_sigext_sub.
have Es : W16.to_sint (lo + hi) = W16.to_sint lo + W16.to_sint hi.
+ by apply W16.to_sintD_small; smt().
have Ed : W16.to_sint (hi - lo) = W16.to_sint hi - W16.to_sint lo.
+ by apply W16.to_sintB_small; smt().
have [Bs [Bb Bc]] := NTRUPlus768NTTRadix2_64Algebra.barrett_reduce_small (lo + hi) _.
+ by rewrite /coeff Es /q; smt().
have [Mb Mc] := mont_mul z (hi - lo) _.
+ rewrite Ed.
  have : `|W16.to_sint z * (W16.to_sint hi - W16.to_sint lo)| <= 3457 * 6914.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
move: Bb Bc; rewrite /coeff Es /q => Bb Bc.
split; first smt().
split; first exact Mb.
split; first exact Bc.
rewrite Mc Ed /decode.
rewrite (_ : W16.to_sint z * (W16.to_sint hi - W16.to_sint lo) * 2775 =
  (W16.to_sint lo - W16.to_sint hi) * (- (W16.to_sint z * 2775))) 1:#ring.
apply mod_mul_eq; first done.
by rewrite modzNm.
qed.
