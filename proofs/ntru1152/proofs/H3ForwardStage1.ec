(* M22 H3 (ported by port_h3.py from M21 H2) adapter: forward stage 1 of the H2 translation (asymmetric split of
   X^1152 - X^576 + 1), in the MixedInverse.sfwd form. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3ForwardView H3Arithmetic H3Common PolynomialBlock MixedInverse.
import Ring.IntID IntOrder.

op s1lo (z lo hi : W16.t) = barrett (lo + fqmul z hi).
op s1hi (z lo hi : W16.t) = barrett (lo + hi - fqmul z hi).

op in_q (a : BArray2304.t) = forall j, 0 <= j < 1152 => -3457 <= observe a j < 3457.
op out_b (a : BArray2304.t) = forall j, 0 <= j < 1152 => -1728 <= observe a j <= 1728.

op [opaque] s1ok (z : W16.t) (A rp : BArray2304.t) (i : int) =
  -1728 <= observe rp i <= 1728 /\ -1728 <= observe rp (i + 576) <= 1728 /\
  sfwd 3457 (decode z) (1 - decode z) (observe A i) (observe A (i + 576)) (observe rp i) (observe rp (i + 576)).

lemma s1_butterfly (z lo hi : W16.t) :
  -3457 < W16.to_sint z < 3457 => -3457 <= W16.to_sint lo < 3457 => -3457 <= W16.to_sint hi < 3457 =>
  -1728 <= W16.to_sint (s1lo z lo hi) <= 1728 /\ -1728 <= W16.to_sint (s1hi z lo hi) <= 1728 /\
  W16.to_sint (s1lo z lo hi) %% 3457 = (W16.to_sint lo + decode z * W16.to_sint hi) %% 3457 /\
  W16.to_sint (s1hi z lo hi) %% 3457 = (W16.to_sint lo + (1 - decode z) * W16.to_sint hi) %% 3457.
proof.
move=> Hz Hl Hh.
have [TB TC] := fqmul_spec z hi _.
+ have : `|W16.to_sint z * W16.to_sint hi| <= 3457 * 3457.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have E1 : W16.to_sint (lo + fqmul z hi) = W16.to_sint lo + W16.to_sint (fqmul z hi) by apply addE; smt().
have E2 : W16.to_sint (lo + hi) = W16.to_sint lo + W16.to_sint hi by apply addE; smt().
have E3 : W16.to_sint (lo + hi - fqmul z hi) = W16.to_sint lo + W16.to_sint hi - W16.to_sint (fqmul z hi).
+ by rewrite subE E2 //; smt().
have [B1 C1] := barrett_spec (lo + fqmul z hi) _; first by rewrite E1; smt().
have [B2 C2] := barrett_spec (lo + hi - fqmul z hi) _; first by rewrite E3; smt().
rewrite /s1lo /s1hi.
split; first exact B1.
split; first exact B2.
split.
+ rewrite C1 E1; apply mod_add_eq => //.
by rewrite C2 E3; apply back; rewrite (_ : W16.to_sint lo + W16.to_sint hi - W16.to_sint (fqmul z hi) -
  (W16.to_sint lo + (1 - decode z) * W16.to_sint hi) = - (W16.to_sint (fqmul z hi) - decode z * W16.to_sint hi)) 1:#ring;
  apply neg0; apply sub0.
qed.

op s1write (z : W16.t) (rp : BArray2304.t) (i : int) =
  let lo = BArray2304.get16 rp i in
  let hi = BArray2304.get16 rp (i + 576) in
  BArray2304.set16 (BArray2304.set16 rp (i + 576) (s1hi z lo hi)) i (s1lo z lo hi).

lemma s1_step (z : W16.t) (A rp : BArray2304.t) (i : int) :
  -3457 < W16.to_sint z < 3457 => 0 <= i < 576 => in_q A =>
  (forall k, 0 <= k < i => s1ok z A rp k) =>
  (forall j, 0 <= j < 1152 => !(0 <= j < i) => !(576 <= j < 576 + i) => observe rp j = observe A j) =>
  (forall k, 0 <= k < i + 1 => s1ok z A (s1write z rp i) k) /\
  (forall j, 0 <= j < 1152 => !(0 <= j < i + 1) => !(576 <= j < 576 + (i + 1)) =>
     observe (s1write z rp i) j = observe A j).
proof.
move=> Hz Hi Hin Hpre Hun.
have G : forall j, 0 <= j < 1152 => j <> i => j <> i + 576 => observe (s1write z rp i) j = observe rp j.
+ move=> j Hj H0 H1.
  by rewrite /s1write /observe /= get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/#.
have E0 := Hun i _ _ _; first 3 smt().
have E1 := Hun (i + 576) _ _ _; first 3 smt().
split.
+ move=> k Hk.
  case (k < i) => Hlt.
  - have := Hpre k _; first smt().
    by rewrite /s1ok G 1..3:/# G 1..3:/#.
  have -> : k = i by smt().
  have R0 : -3457 <= W16.to_sint (BArray2304.get16 rp i) < 3457.
  + by have := Hin i _; [smt() | rewrite -E0 /observe].
  have R1 : -3457 <= W16.to_sint (BArray2304.get16 rp (i + 576)) < 3457.
  + by have := Hin (i + 576) _; [smt() | rewrite -E1 /observe].
  rewrite /s1ok /observe /s1write /=.
  rewrite get_set16 1:/# /= get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
  move: E0 E1; rewrite /observe => E0 E1.
  rewrite /sfwd -E0 -E1.
  exact (s1_butterfly z _ _ Hz R0 R1).
move=> j Hj H0 H1.
rewrite G 1..3:/#.
by apply Hun; smt().
qed.

lemma stage1_functional (A : BArray2304.t) : in_q A =>
  hoare [H3Fwd.stage1 : rp = A ==>
    res.`2 = W64.of_int 2 /\ res.`3 = zETAS /\ forall k, 0 <= k < 576 => s1ok (ztab 1) A res.`1 k].
proof.
move=> Hin.
have Hz : -3457 < W16.to_sint (ztab 1) < 3457 by rewrite /ztab /zlist /= W16.of_sintK /W16.smod.
proc.
while (zetasp = zETAS /\ k = W64.of_int 2 /\ zeta_0 = ztab 1 /\ 0 <= W64.to_uint i <= 576 /\
       (forall k, 0 <= k < W64.to_uint i => s1ok (ztab 1) A rp k) /\
       (forall j, 0 <= j < 1152 => !(0 <= j < W64.to_uint i) => !(576 <= j < 576 + W64.to_uint i) =>
          observe rp j = observe A j)).
+ wp.
  ecall (barrett_h x).
  wp.
  ecall (barrett_h x).
  wp.
  ecall (fqmul_h zeta_0 a1).
  wp; skip => /> &hr H0 H1 Hpre Hun Hlt.
  have Hi : W64.to_uint i{hr} < 576 by move: Hlt; rewrite ultE uint_small.
  have [S1 S2] := s1_step (ztab 1) A rp{hr} (W64.to_uint i{hr}) Hz _ Hin Hpre Hun; first smt().
  rewrite (w64_add _ 576) 1,2:/# w64_inc 1:/#.
  move: S1 S2; rewrite /s1write /s1lo /s1hi /= => S1 S2.
  split; first smt().
  split; first by move=> k Hk0 Hk1; apply S1; smt().
  by move=> j Hj0 Hj1 Ha Hb; apply S2; smt().
wp; skip => />.
split.
+ split; first by have := ztab_eq 1 _ => // <-.
  smt().
move=> i rp Hexit _ H0 H1 Hpre Hun k Hk0 Hk1.
have Ei : W64.to_uint i = 576 by move: Hexit; rewrite ultE uint_small; smt().
by apply Hpre; smt().
qed.
