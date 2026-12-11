(* M20 R3 adapter: NTRU+768 ref final inverse stage (inverse of the asymmetric
   trinomial split), in the form consumed by MixedInverse.split_cancel. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 R3Target PolynomialBlock MixedInverse.
require import NTRUInverseArithmetic NTRUInverseRadix2Common NTRUInverseRadix3.
require import NTRUPlus768BasemulProof.
import Ring.IntID IntOrder.

op kw : W16.t = W16.of_int 63871.
op nw : W16.t = W16.of_int 64725.
op n2w : W16.t = W16.of_int 63914.

op fin_input (a : BArray1536.t) = forall j, 0 <= j < 768 => -10371 <= observe a j < 10371.

op [opaque] fin_ok (ap rp : BArray1536.t) (i : int) =
  -3457 <= observe rp i < 3457 /\ -3457 <= observe rp (i + 384) < 3457 /\
  observe rp i %% 3457 =
    (decode nw * ((observe ap i + observe ap (i + 384)) -
                  decode kw * (observe ap i - observe ap (i + 384)))) %% 3457 /\
  observe rp (i + 384) %% 3457 =
    (decode n2w * (decode kw * (observe ap i - observe ap (i + 384)))) %% 3457.

op f2w (lo hi : W16.t) = montgomery_reduce (mul_i16 kw (lo - hi)).
op f0w (lo hi : W16.t) = montgomery_reduce (mul_i16 nw (lo + hi - f2w lo hi)).
op f1w (lo hi : W16.t) = montgomery_reduce (mul_i16 n2w (f2w lo hi)).

lemma wvals : W16.to_sint kw = -1665 /\ W16.to_sint nw = -811 /\ W16.to_sint n2w = -1622.
proof. by rewrite /kw /nw /n2w !W16.of_sintK /W16.smod. qed.

lemma fin_butterfly (lo hi : W16.t) :
  -10371 <= W16.to_sint lo < 10371 => -10371 <= W16.to_sint hi < 10371 =>
  -3457 <= W16.to_sint (f0w lo hi) < 3457 /\ -3457 <= W16.to_sint (f1w lo hi) < 3457 /\
  W16.to_sint (f0w lo hi) %% 3457 =
    (decode nw * ((W16.to_sint lo + W16.to_sint hi) -
                  decode kw * (W16.to_sint lo - W16.to_sint hi))) %% 3457 /\
  W16.to_sint (f1w lo hi) %% 3457 =
    (decode n2w * (decode kw * (W16.to_sint lo - W16.to_sint hi))) %% 3457.
proof.
move=> Hl Hh.
have [K [N N2]] := wvals.
have Ed : W16.to_sint (lo - hi) = W16.to_sint lo - W16.to_sint hi.
+ by apply W16.to_sintB_small; smt().
have Es : W16.to_sint (lo + hi) = W16.to_sint lo + W16.to_sint hi.
+ by apply W16.to_sintD_small; smt().
have [T2b T2c] := mont_mul kw (lo - hi) _; first by rewrite K Ed; smt().
have F2 : -3457 <= W16.to_sint (f2w lo hi) < 3457 by rewrite /f2w; exact T2b.
have E1 : W16.to_sint (lo + hi - f2w lo hi) = W16.to_sint lo + W16.to_sint hi - W16.to_sint (f2w lo hi).
+ by rewrite W16.to_sintB_small Es; smt().
have [T0b T0c] := mont_mul nw (lo + hi - f2w lo hi) _.
+ rewrite N E1.
  have : `|W16.to_sint lo + W16.to_sint hi - W16.to_sint (f2w lo hi)| <= 24199.
  - by rewrite ler_norml; move: F2 Hl Hh; smt().
  rewrite ler_norml; smt().
have [T1b T1c] := mont_mul n2w (f2w lo hi) _; first by rewrite N2; move: F2; smt().
have C2 : W16.to_sint (f2w lo hi) %% 3457 = (decode kw * (W16.to_sint lo - W16.to_sint hi)) %% 3457.
+ by rewrite /f2w T2c dec_mul Ed mulrC.
split; first exact T0b.
split; first exact T1b.
split.
+ rewrite /f0w T0c dec_mul E1 mulrC.
  apply mod_mul_eq; first done.
  rewrite (_ : W16.to_sint lo + W16.to_sint hi - W16.to_sint (f2w lo hi) =
               (W16.to_sint lo + W16.to_sint hi) + (- W16.to_sint (f2w lo hi))) 1:#ring.
  rewrite (_ : W16.to_sint lo + W16.to_sint hi - decode kw * (W16.to_sint lo - W16.to_sint hi) =
               (W16.to_sint lo + W16.to_sint hi) + (- (decode kw * (W16.to_sint lo - W16.to_sint hi)))) 1:#ring.
  apply mod_add_eq; first done.
  by rewrite -modzNm C2 modzNm.
rewrite /f1w T1c dec_mul mulrC.
by apply mod_mul_eq.
qed.

op fwrite (rp : BArray1536.t) (i : int) =
  let lo = BArray1536.get16 rp i in
  let hi = BArray1536.get16 rp (i + 384) in
  BArray1536.set16 (BArray1536.set16 rp i (f0w lo hi)) (i + 384) (f1w lo hi).

lemma fin_step (ap rp : BArray1536.t) (i : int) :
  0 <= i < 384 => fin_input ap =>
  (forall k, 0 <= k < i => fin_ok ap rp k) =>
  (forall j, 0 <= j < 768 => !(0 <= j < i) => !(384 <= j < 384 + i) => observe rp j = observe ap j) =>
  (forall k, 0 <= k < i + 1 => fin_ok ap (fwrite rp i) k) /\
  (forall j, 0 <= j < 768 => !(0 <= j < i + 1) => !(384 <= j < 384 + (i + 1)) =>
     observe (fwrite rp i) j = observe ap j).
proof.
move=> Hi Hin Hpre Hun.
have G : forall j, 0 <= j < 768 => j <> i => j <> i + 384 => observe (fwrite rp i) j = observe rp j.
+ move=> j Hj H0 H1.
  by rewrite /fwrite /observe /= get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/#.
have E0 := Hun i _ _ _; first 3 smt().
have E1 := Hun (i + 384) _ _ _; first 3 smt().
split.
+ move=> k Hk.
  case (k < i) => Hlt.
  - have := Hpre k _; first smt().
    rewrite /fin_ok G 1..3:/# G 1..3:/# //.
  have -> : k = i by smt().
  have R0 : -10371 <= W16.to_sint (BArray1536.get16 rp i) < 10371.
  + by have := Hin i _; [smt() | rewrite -E0 /observe].
  have R1 : -10371 <= W16.to_sint (BArray1536.get16 rp (i + 384)) < 10371.
  + by have := Hin (i + 384) _; [smt() | rewrite -E1 /observe].
  have Hr : 0 <= i /\ i + 384 < 768 by smt().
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

lemma final_functional (ap : BArray1536.t) : fin_input ap =>
  hoare [R3Target.M.inv__Final__jade_ntruplus_ntruplus768_amd64_ref_invntt_final :
    rp = ap ==> forall k, 0 <= k < 384 => fin_ok ap res k].
proof.
move=> Hin.
proc.
while (0 <= W64.to_uint i <= 384 /\
       (forall k, 0 <= k < W64.to_uint i => fin_ok ap rp k) /\
       (forall j, 0 <= j < 768 => !(0 <= j < W64.to_uint i) => !(384 <= j < 384 + W64.to_uint i) =>
          observe rp j = observe ap j)).
+ wp.
  ecall (final_montgomery acc). ecall (final_mul_i16 n2w t2).
  wp.
  ecall (final_montgomery acc). ecall (final_mul_i16 nw td).
  wp.
  ecall (final_montgomery acc). ecall (final_mul_i16 kw td).
  wp; skip => /> &hr H0 H1 Hpre Hun Hlt.
  have Hi : W64.to_uint i{hr} < 384 by move: Hlt; rewrite ultE uint_small.
  have [S1 S2] := fin_step ap rp{hr} (W64.to_uint i{hr}) _ Hin Hpre Hun; first smt().
  rewrite (w64_add _ 384) 1,2:/# w64_inc 1:/#.
  move: S1 S2; rewrite /fwrite /f0w /f1w /f2w /= => S1 S2.
  split; first smt().
  split; first by move=> k Hk0 Hk1; apply S1; smt().
  by move=> j Hj0 Hj1 Ha Hb; apply S2; smt().
wp; skip => />.
split; first smt().
move=> i rp Hexit H0 H1 Hpre Hun k Hk0 Hk1.
have Ei : W64.to_uint i = 384 by move: Hexit; rewrite ultE uint_small; smt().
by apply Hpre; smt().
qed.
