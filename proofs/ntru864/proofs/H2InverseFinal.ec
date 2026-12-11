(* M21 H2 adapter: final inverse stage of the H2 translation (inverse of the
   asymmetric trinomial split with the n^-1 normalisation), in the form consumed
   by MixedInverse.split_cancel. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2InverseView H2Arithmetic H2Common PolynomialBlock MixedInverse.
require import H2ForwardStage1.
import Ring.IntID IntOrder.

op fkk : W16.t = W16.of_int (- 1665).
op fnn : W16.t = W16.of_int (- 1693).
op fn2 : W16.t = W16.of_int 71.

op f1w (a0 a1 : W16.t) = fqmul fkk (a0 - a1).
op f0w (a0 a1 : W16.t) = fqmul fnn (barrett (a0 + a1) - f1w a0 a1).
op f2w (a0 a1 : W16.t) = fqmul fn2 (f1w a0 a1).

lemma fvals : W16.to_sint fkk = -1665 /\ W16.to_sint fnn = -1693 /\ W16.to_sint fn2 = 71.
proof. by rewrite /fkk /fnn /fn2 !W16.of_sintK /W16.smod. qed.

lemma fin_butterfly (a0 a1 : W16.t) :
  -3457 <= W16.to_sint a0 < 3457 => -3457 <= W16.to_sint a1 < 3457 =>
  -3457 <= W16.to_sint (f0w a0 a1) < 3457 /\ -3457 <= W16.to_sint (f2w a0 a1) < 3457 /\
  W16.to_sint (f0w a0 a1) %% 3457 =
    (decode fnn * ((W16.to_sint a0 + W16.to_sint a1) - decode fkk * (W16.to_sint a0 - W16.to_sint a1))) %% 3457 /\
  W16.to_sint (f2w a0 a1) %% 3457 =
    (decode fn2 * (decode fkk * (W16.to_sint a0 - W16.to_sint a1))) %% 3457.
proof.
move=> H0 H1.
have [K [N N2]] := fvals.
have Ed : W16.to_sint (a0 - a1) = W16.to_sint a0 - W16.to_sint a1 by apply subE; smt().
have Es : W16.to_sint (a0 + a1) = W16.to_sint a0 + W16.to_sint a1 by apply addE; smt().
have [T1b T1c] := fqmul_spec fkk (a0 - a1) _; first by rewrite K Ed; smt().
move: T1b T1c; rewrite -/(f1w a0 a1) => T1b T1c.
have [B0 C0] := barrett_spec (a0 + a1) _; first by rewrite Es; smt().
have Ex : W16.to_sint (barrett (a0 + a1) - f1w a0 a1) = W16.to_sint (barrett (a0 + a1)) - W16.to_sint (f1w a0 a1).
+ by apply subE; smt().
have [T0b T0c] := fqmul_spec fnn (barrett (a0 + a1) - f1w a0 a1) _; first by rewrite N Ex; smt().
have [T2b T2c] := fqmul_spec fn2 (f1w a0 a1) _; first by rewrite N2; smt().
rewrite /f0w /f2w.
split; first exact T0b.
split; first exact T2b.
split.
+ rewrite T0c Ex; apply back.
  have -> : decode fnn * (W16.to_sint (barrett (a0 + a1)) - W16.to_sint (f1w a0 a1)) -
            decode fnn * (W16.to_sint a0 + W16.to_sint a1 - decode fkk * (W16.to_sint a0 - W16.to_sint a1)) =
            decode fnn * ((W16.to_sint (barrett (a0 + a1)) - (W16.to_sint a0 + W16.to_sint a1)) -
                          (W16.to_sint (f1w a0 a1) - decode fkk * (W16.to_sint a0 - W16.to_sint a1))) by ring.
  apply mul0.
  have -> : W16.to_sint (barrett (a0 + a1)) - (W16.to_sint a0 + W16.to_sint a1) -
            (W16.to_sint (f1w a0 a1) - decode fkk * (W16.to_sint a0 - W16.to_sint a1)) =
            (W16.to_sint (barrett (a0 + a1)) - (W16.to_sint a0 + W16.to_sint a1)) +
            (- (W16.to_sint (f1w a0 a1) - decode fkk * (W16.to_sint a0 - W16.to_sint a1))) by ring.
  apply add0; first by apply sub0; rewrite C0 Es.
  by apply neg0; apply sub0; rewrite T1c Ed.
rewrite T2c; apply back.
have -> : decode fn2 * W16.to_sint (f1w a0 a1) - decode fn2 * (decode fkk * (W16.to_sint a0 - W16.to_sint a1)) =
          decode fn2 * (W16.to_sint (f1w a0 a1) - decode fkk * (W16.to_sint a0 - W16.to_sint a1)) by ring.
by apply mul0; apply sub0; rewrite T1c Ed.
qed.

op [opaque] fin_ok (A rp : BArray1728.t) (i : int) =
  -3457 <= observe rp i < 3457 /\ -3457 <= observe rp (i + 432) < 3457 /\
  observe rp i %% 3457 =
    (decode fnn * ((observe A i + observe A (i + 432)) - decode fkk * (observe A i - observe A (i + 432)))) %% 3457 /\
  observe rp (i + 432) %% 3457 = (decode fn2 * (decode fkk * (observe A i - observe A (i + 432)))) %% 3457.

op fwrite (rp : BArray1728.t) (i : int) =
  let a0 = BArray1728.get16 rp i in
  let a1 = BArray1728.get16 rp (i + 432) in
  BArray1728.set16 (BArray1728.set16 rp i (f0w a0 a1)) (i + 432) (f2w a0 a1).

lemma fin_step (A rp : BArray1728.t) (i : int) :
  0 <= i < 432 => in_q A =>
  (forall k, 0 <= k < i => fin_ok A rp k) =>
  (forall j, 0 <= j < 864 => !(0 <= j < i) => !(432 <= j < 432 + i) => observe rp j = observe A j) =>
  (forall k, 0 <= k < i + 1 => fin_ok A (fwrite rp i) k) /\
  (forall j, 0 <= j < 864 => !(0 <= j < i + 1) => !(432 <= j < 432 + (i + 1)) =>
     observe (fwrite rp i) j = observe A j).
proof.
move=> Hi Hin Hpre Hun.
have G : forall j, 0 <= j < 864 => j <> i => j <> i + 432 => observe (fwrite rp i) j = observe rp j.
+ move=> j Hj H0 H1.
  by rewrite /fwrite /observe /= get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/#.
have E0 := Hun i _ _ _; first 3 smt().
have E1 := Hun (i + 432) _ _ _; first 3 smt().
split.
+ move=> k Hk.
  case (k < i) => Hlt.
  - have := Hpre k _; first smt().
    by rewrite /fin_ok G 1..3:/# G 1..3:/#.
  have -> : k = i by smt().
  have R0 : -3457 <= W16.to_sint (BArray1728.get16 rp i) < 3457.
  + by have := Hin i _; [smt() | rewrite -E0 /observe].
  have R1 : -3457 <= W16.to_sint (BArray1728.get16 rp (i + 432)) < 3457.
  + by have := Hin (i + 432) _; [smt() | rewrite -E1 /observe].
  rewrite /fin_ok /observe /fwrite /=.
  rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
  rewrite get_set16 1:/# /=.
  move: E0 E1; rewrite /observe => E0 E1.
  rewrite -E0 -E1.
  exact (fin_butterfly _ _ R0 R1).
move=> j Hj H0 H1.
rewrite G 1..3:/#.
by apply Hun; smt().
qed.

lemma final_functional (A : BArray1728.t) : in_q A =>
  hoare [H2Inv.ifinal : rp = A ==> forall k, 0 <= k < 432 => fin_ok A res k].
proof.
move=> Hin.
proc.
while (0 <= W64.to_uint i <= 432 /\
       (forall k, 0 <= k < W64.to_uint i => fin_ok A rp k) /\
       (forall j, 0 <= j < 864 => !(0 <= j < W64.to_uint i) => !(432 <= j < 432 + W64.to_uint i) =>
          observe rp j = observe A j)).
+ exists* rp, i; elim* => R I.
  conseq (_ : rp = R /\ i = I /\ W64.to_uint I < 432 ==> rp = fwrite R (W64.to_uint I) /\ i = I + W64.one).
  - move=> &hr [[-> ->] [#] H0 H1 Hpre Hun Hlt].
    by move: Hlt; rewrite ultE uint_small; smt().
  - move=> &hr [[-> ->] [#] H0 H1 Hpre Hun Hlt] i0 rp0 [-> ->].
    have Hi : W64.to_uint i{hr} < 432 by move: Hlt; rewrite ultE uint_small; smt().
    have [S1 S2] := fin_step A rp{hr} (W64.to_uint i{hr}) _ Hin Hpre Hun; first smt().
    rewrite w64_inc 1:/#.
    split; first smt().
    split; first by move=> k Hk; apply S1; smt().
    by move=> j Hj Ha Hb; apply S2; smt().
  inline H2Target.M.__barrett_reduce H2Target.M.__fqmul H2Target.M.__montgomery_reduce.
  wp; skip => /> HI.
  rewrite (w64_add I 432) 1,2:/#.
  by rewrite /fwrite /f0w /f1w /f2w /fkk /fnn /fn2 /barrett /NTRUPlus768NTTRadix2_64Proof.barrett_reduce
          /fqmul /montgomery_reduce /mul_i16 /=.
wp; skip => />.
split; first smt().
move=> i rp Hexit H0 H1 Hpre Hun k Hk0 Hk1.
have Ei : W64.to_uint i = 432 by move: Hexit; rewrite ultE uint_small; smt().
by apply Hpre; smt().
qed.
