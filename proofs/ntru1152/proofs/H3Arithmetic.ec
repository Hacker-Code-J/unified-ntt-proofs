(* M22 H3 (ported by port_h3.py from M21 H2) adapter: 16-bit arithmetic of the H2 translation, connected to the
   unchanged M11 NTRU+ word lemmas (same q = 3457, same Barrett and Montgomery
   code shape) by procedure-level identity. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import H3Target PolynomialBlock.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require NTRUPlus768NTTRadix2_64Proof NTRUPlus768NTTRadix2_64Algebra.
import Ring.IntID IntOrder.

op decode (z : W16.t) : int = (W16.to_sint z * 2775) %% 3457.
op barrett (a : W16.t) : W16.t = NTRUPlus768NTTRadix2_64Proof.barrett_reduce a.
op fqmul (a b : W16.t) : W16.t = montgomery_reduce (mul_i16 a b).

lemma barrett_h (x : W16.t) :
  hoare [H3Target.M.__barrett_reduce : a = x ==> res = barrett x].
proof. by proc; auto. qed.

lemma fqmul_h (x y : W16.t) :
  hoare [H3Target.M.__fqmul : a = x /\ b = y ==> res = fqmul x y].
proof. by proc; inline *; auto. qed.

lemma mul_i16_h (x y : W16.t) :
  hoare [H3Target.M.__mul_i16 : a = x /\ b = y ==> res = mul_i16 x y].
proof. by proc; auto. qed.

lemma montgomery_h (x : W32.t) :
  hoare [H3Target.M.__montgomery_reduce : a = x ==> res = montgomery_reduce x].
proof. by proc; auto. qed.

lemma barrett_spec (a : W16.t) : -6 * 3457 <= W16.to_sint a < 6 * 3457 =>
  -1728 <= W16.to_sint (barrett a) <= 1728 /\ W16.to_sint (barrett a) %% 3457 = W16.to_sint a %% 3457.
proof.
move=> H.
have [_ [B C]] := NTRUPlus768NTTRadix2_64Algebra.barrett_reduce_small a _; first by rewrite /coeff /q.
by move: B C; rewrite /coeff /q /barrett.
qed.

lemma fqmul_spec (z x : W16.t) :
  -32768 * 3457 <= W16.to_sint z * W16.to_sint x < 32768 * 3457 =>
  -3457 <= W16.to_sint (fqmul z x) < 3457 /\
  W16.to_sint (fqmul z x) %% 3457 = (decode z * W16.to_sint x) %% 3457.
proof.
move=> H.
have E : mul_i16 z x = W32.of_int (W16.to_sint z * W16.to_sint x).
+ by rewrite /mul_i16 !sigextu32E W32.of_intM.
have := montgomery_reduce_of_int (W16.to_sint z * W16.to_sint x) _.
+ by rewrite /R /q /=; move: H; smt().
rewrite -E /coeff /q /Rinv /fqmul => [[B C]].
split; first exact B.
rewrite C /decode.
rewrite (_ : W16.to_sint z * W16.to_sint x * 2775 = (W16.to_sint z * 2775) * W16.to_sint x) 1:#ring.
by rewrite modzMml.
qed.

lemma addE (x y : W16.t) : -32768 <= W16.to_sint x + W16.to_sint y < 32768 =>
  W16.to_sint (x + y) = W16.to_sint x + W16.to_sint y.
proof. by move=> H; apply W16.to_sintD_small; smt(). qed.

lemma subE (x y : W16.t) : -32768 <= W16.to_sint x - W16.to_sint y < 32768 =>
  W16.to_sint (x - y) = W16.to_sint x - W16.to_sint y.
proof. by move=> H; apply W16.to_sintB_small; smt(). qed.
