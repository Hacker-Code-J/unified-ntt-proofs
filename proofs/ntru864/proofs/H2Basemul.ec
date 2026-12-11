(* M21 H2 adapter: cubic base multiplication of the H2 translation. Each output
   block (3 coefficients at 3k) is the product of the input blocks modulo
   X^3 - decode(zw k), with zw k = +-zetas[144 + k/2]. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2Arithmetic H2Common PolynomialBlock MixedInverse.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require import H2ForwardRadix3.
import Ring.IntID IntOrder.

op mont (x : int) : W16.t = montgomery_reduce (W32.of_int x).

lemma mont_spec (x : int) : -32768 * 3457 <= x < 32768 * 3457 =>
  -3457 <= W16.to_sint (mont x) < 3457 /\ (W16.to_sint (mont x) - x * 2775) %% 3457 = 0.
proof.
move=> H.
have := montgomery_reduce_of_int x _; first by rewrite /R /q /=; smt().
rewrite /coeff /q /Rinv /mont => [[B C]].
split; first exact B.
by apply sub0; rewrite C.
qed.

lemma mulE (x y : W16.t) : mul_i16 x y = W32.of_int (W16.to_sint x * W16.to_sint y).
proof. by rewrite /mul_i16 !sigextu32E W32.of_intM. qed.

lemma mred (w v u s c d z : int) :
  (w - 867 * v * 2775) %% 3457 = 0 => (v - (u * z + c) * 2775) %% 3457 = 0 =>
  (u - s * 2775) %% 3457 = 0 => (d - z * 2775) %% 3457 = 0 => (w - (c + d * s)) %% 3457 = 0.
proof.
move=> Ew Ev Eu Ed.
have -> : w - (c + d * s) =
  (w - 867 * v * 2775) + (867 * 2775) * (v - (u * z + c) * 2775) +
  (867 * 2775 * 2775 * z) * (u - s * 2775) + (- s) * (d - z * 2775) +
  (z * 2775 * s + c) * (867 * 2775 * 2775 - 1) by ring.
apply add0; first apply add0; first apply add0; first apply add0.
- done.
- by apply mul0.
- by apply mul0.
- by apply mul0.
by apply mul0.
qed.

lemma mred0 (w v c : int) :
  (w - 867 * v * 2775) %% 3457 = 0 => (v - c * 2775) %% 3457 = 0 => (w - c) %% 3457 = 0.
proof.
move=> Ew Ev.
have -> : w - c = (w - 867 * v * 2775) + (867 * 2775) * (v - c * 2775) + c * (867 * 2775 * 2775 - 1) by ring.
apply add0; first apply add0.
- done.
- by apply mul0.
by apply mul0.
qed.

(* the three output words of one block, in the operation order of the code *)
op g (X : BArray1728.t) (j : int) = BArray1728.get16 X j.
op bu0 (A B : BArray1728.t) (o : int) =
  montgomery_reduce (mul_i16 (g A (o + 2)) (g B (o + 1)) + mul_i16 (g A (o + 1)) (g B (o + 2))).
op bu1 (A B : BArray1728.t) (o : int) = montgomery_reduce (mul_i16 (g A (o + 2)) (g B (o + 2))).
op bv0 (A B : BArray1728.t) (o : int) (z : W16.t) =
  montgomery_reduce (mul_i16 (bu0 A B o) z + mul_i16 (g A o) (g B o)).
op bv1 (A B : BArray1728.t) (o : int) (z : W16.t) =
  montgomery_reduce (mul_i16 (bu1 A B o) z + mul_i16 (g A o) (g B (o + 1)) + mul_i16 (g A (o + 1)) (g B o)).
op bv2 (A B : BArray1728.t) (o : int) =
  montgomery_reduce (mul_i16 (g A (o + 2)) (g B o) + mul_i16 (g A (o + 1)) (g B (o + 1)) + mul_i16 (g A o) (g B (o + 2))).
op bw (x : W16.t) = montgomery_reduce (mul_i16 x (W16.of_int 867)).

op bm3 (R A B : BArray1728.t) (o : int) (z : W16.t) =
  BArray1728.set16 (BArray1728.set16 (BArray1728.set16 R o (bw (bv0 A B o z)))
    (o + 1) (bw (bv1 A B o z))) (o + 2) (bw (bv2 A B o)).

op [opaque] bmok (A B R : BArray1728.t) (o : int) (z : W16.t) =
  -3457 <= observe R o < 3457 /\ -3457 <= observe R (o + 1) < 3457 /\ -3457 <= observe R (o + 2) < 3457 /\
  (observe R o - (observe A o * observe B o +
     decode z * (observe A (o + 1) * observe B (o + 2) + observe A (o + 2) * observe B (o + 1)))) %% 3457 = 0 /\
  (observe R (o + 1) - (observe A o * observe B (o + 1) + observe A (o + 1) * observe B o +
     decode z * (observe A (o + 2) * observe B (o + 2)))) %% 3457 = 0 /\
  (observe R (o + 2) - (observe A o * observe B (o + 2) + observe A (o + 1) * observe B (o + 1) +
     observe A (o + 2) * observe B o)) %% 3457 = 0.

lemma bm3_values (A B : BArray1728.t) (o : int) (z : W16.t) :
  0 <= o => o + 2 < 864 => bnd A => bnd B => -3457 < W16.to_sint z < 3457 =>
  let a0 = observe A o in let a1 = observe A (o + 1) in let a2 = observe A (o + 2) in
  let b0 = observe B o in let b1 = observe B (o + 1) in let b2 = observe B (o + 2) in
  -3457 <= W16.to_sint (bw (bv0 A B o z)) < 3457 /\
  -3457 <= W16.to_sint (bw (bv1 A B o z)) < 3457 /\
  -3457 <= W16.to_sint (bw (bv2 A B o)) < 3457 /\
  (W16.to_sint (bw (bv0 A B o z)) - (a0 * b0 + decode z * (a1 * b2 + a2 * b1))) %% 3457 = 0 /\
  (W16.to_sint (bw (bv1 A B o z)) - (a0 * b1 + a1 * b0 + decode z * (a2 * b2))) %% 3457 = 0 /\
  (W16.to_sint (bw (bv2 A B o)) - (a0 * b2 + a1 * b1 + a2 * b0)) %% 3457 = 0.
proof.
move=> Ho Ho2 HA HB Hz /=.
have A0 := HA o _; first smt(). have A1 := HA (o + 1) _; first smt(). have A2 := HA (o + 2) _; first smt().
have B0 := HB o _; first smt(). have B1 := HB (o + 1) _; first smt(). have B2 := HB (o + 2) _; first smt().
move: A0 A1 A2 B0 B1 B2; rewrite /observe -/(g A o) -/(g A (o + 1)) -/(g A (o + 2)) -/(g B o) -/(g B (o + 1)) -/(g B (o + 2)).
pose a0 := W16.to_sint (g A o). pose a1 := W16.to_sint (g A (o + 1)). pose a2 := W16.to_sint (g A (o + 2)).
pose b0 := W16.to_sint (g B o). pose b1 := W16.to_sint (g B (o + 1)). pose b2 := W16.to_sint (g B (o + 2)).
move=> A0 A1 A2 B0 B1 B2.
have Pb : forall (x y : int), -1728 <= x <= 1728 => -1728 <= y <= 1728 => -2985984 <= x * y <= 2985984.
+ move=> x y Hx Hy.
  have : `|x * y| <= 1728 * 1728 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  by rewrite ler_norml; smt().
have Pq : forall (x y : int), -3457 <= x < 3457 => -3457 < y < 3457 => -11951849 <= x * y <= 11951849.
+ move=> x y Hx Hy.
  have : `|x * y| <= 3457 * 3457 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  by rewrite ler_norml; smt().
(* first-round reductions *)
have Eu0 : bu0 A B o = mont (a2 * b1 + a1 * b2) by rewrite /bu0 /mont !mulE W32.of_intD.
have Eu1 : bu1 A B o = mont (a2 * b2) by rewrite /bu1 /mont !mulE.
have [U0b U0c] := mont_spec (a2 * b1 + a1 * b2) _; first by have := Pb a2 b1 A2 B1; have := Pb a1 b2 A1 B2; smt().
have [U1b U1c] := mont_spec (a2 * b2) _; first by have := Pb a2 b2 A2 B2; smt().
move: U0b U0c U1b U1c; rewrite -Eu0 -Eu1 => U0b U0c U1b U1c.
(* second round *)
have Ev0 : bv0 A B o z = mont (W16.to_sint (bu0 A B o) * W16.to_sint z + a0 * b0).
+ by rewrite /bv0 /mont !mulE W32.of_intD.
have Ev1 : bv1 A B o z = mont (W16.to_sint (bu1 A B o) * W16.to_sint z + a0 * b1 + a1 * b0).
+ by rewrite /bv1 /mont !mulE !W32.of_intD.
have Ev2 : bv2 A B o = mont (a2 * b0 + a1 * b1 + a0 * b2) by rewrite /bv2 /mont !mulE !W32.of_intD.
have [V0b V0c] := mont_spec (W16.to_sint (bu0 A B o) * W16.to_sint z + a0 * b0) _.
+ by have := Pq (W16.to_sint (bu0 A B o)) (W16.to_sint z) U0b Hz; have := Pb a0 b0 A0 B0; smt().
have [V1b V1c] := mont_spec (W16.to_sint (bu1 A B o) * W16.to_sint z + a0 * b1 + a1 * b0) _.
+ by have := Pq (W16.to_sint (bu1 A B o)) (W16.to_sint z) U1b Hz; have := Pb a0 b1 A0 B1; have := Pb a1 b0 A1 B0; smt().
have [V2b V2c] := mont_spec (a2 * b0 + a1 * b1 + a0 * b2) _.
+ by have := Pb a2 b0 A2 B0; have := Pb a1 b1 A1 B1; have := Pb a0 b2 A0 B2; smt().
move: V0b V0c V1b V1c V2b V2c; rewrite -Ev0 -Ev1 -Ev2 => V0b V0c V1b V1c V2b V2c.
(* final scaling by RSQ *)
have W : forall (x : W16.t), -3457 <= W16.to_sint x < 3457 =>
  -3457 <= W16.to_sint (bw x) < 3457 /\ (W16.to_sint (bw x) - 867 * W16.to_sint x * 2775) %% 3457 = 0.
+ move=> x Hx.
  have Ew : bw x = mont (W16.to_sint x * 867).
  - by rewrite /bw /mont mulE W16.of_sintK /W16.smod.
  have [Wb Wc] := mont_spec (W16.to_sint x * 867) _; first smt().
  rewrite Ew; split; first exact Wb.
  by move: Wc; rewrite (_ : W16.to_sint (mont (W16.to_sint x * 867)) - W16.to_sint x * 867 * 2775 =
       W16.to_sint (mont (W16.to_sint x * 867)) - 867 * W16.to_sint x * 2775) 1:#ring.
have [W0b W0c] := W _ V0b.
have [W1b W1c] := W _ V1b.
have [W2b W2c] := W _ V2b.
have Ed : (decode z - W16.to_sint z * 2775) %% 3457 = 0 by rewrite /decode; apply sub0; rewrite modz_mod.
split; first exact W0b.
split; first exact W1b.
split; first exact W2b.
split.
+ have := mred _ _ _ _ (a0 * b0) _ _ W0c V0c U0c Ed.
  by rewrite (_ : a1 * b2 + a2 * b1 = a2 * b1 + a1 * b2) 1:#ring.
split.
+ move: V1c; rewrite -addrA => V1c.
  by have := mred _ _ _ _ (a0 * b1 + a1 * b0) _ _ W1c V1c U1c Ed.
have := mred0 _ _ (a2 * b0 + a1 * b1 + a0 * b2) W2c V2c.
by rewrite (_ : a2 * b0 + a1 * b1 + a0 * b2 = a0 * b2 + a1 * b1 + a2 * b0) 1:#ring.
qed.

(* ---- one block write ---- *)
lemma bm3_get (R A B : BArray1728.t) (o : int) (z : W16.t) : 0 <= o => o + 2 < 864 =>
  BArray1728.get16 (bm3 R A B o z) o = bw (bv0 A B o z) /\
  BArray1728.get16 (bm3 R A B o z) (o + 1) = bw (bv1 A B o z) /\
  BArray1728.get16 (bm3 R A B o z) (o + 2) = bw (bv2 A B o).
proof.
move=> H0 H2; rewrite /bm3.
split; first by rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/#.
split; first by rewrite get_set16 1:/# ifF 1:/# get_set16 1:/#.
by rewrite get_set16 1:/#.
qed.

lemma bm3_frame (R A B : BArray1728.t) (o : int) (z : W16.t) (j : int) : 0 <= o => o + 2 < 864 =>
  j <> o => j <> o + 1 => j <> o + 2 => observe (bm3 R A B o z) j = observe R j.
proof. by move=> H0 H2 J0 J1 J2; rewrite /observe /bm3 !get_set16 1..3:/# ifF 1:/# ifF 1:/# ifF 1:/#. qed.

lemma bm3_ok (R A B : BArray1728.t) (o : int) (z : W16.t) :
  0 <= o => o + 2 < 864 => bnd A => bnd B => -3457 < W16.to_sint z < 3457 => bmok A B (bm3 R A B o z) o z.
proof.
move=> H0 H2 HA HB Hz.
have [G0 [G1 G2]] := bm3_get R A B o z H0 H2.
have := bm3_values A B o z H0 H2 HA HB Hz.
by rewrite /bmok /observe G0 G1 G2 /=.
qed.

lemma bmok_frame (A B R R' : BArray1728.t) (o : int) (z : W16.t) :
  observe R' o = observe R o => observe R' (o + 1) = observe R (o + 1) => observe R' (o + 2) = observe R (o + 2) =>
  bmok A B R o z => bmok A B R' o z.
proof. by rewrite /bmok => -> -> ->. qed.

op zw (k : int) : W16.t = if k %% 2 = 0 then ztab (144 + k %/ 2) else - ztab (144 + k %/ 2).

op bmall (A B R : BArray1728.t) (n : int) = forall k, 0 <= k < n => bmok A B R (3 * k) (zw k).

lemma negE (z : W16.t) : -3457 < W16.to_sint z < 3457 => W16.to_sint (- z) = - W16.to_sint z.
proof.
move=> Hz.
have Z0 : W16.to_sint W16.zero = 0 by rewrite W16.to_sintE /W16.smod.
have E := subE W16.zero z _; first by rewrite Z0; smt().
by move: E; rewrite Z0 /=.
qed.

lemma bm_step (A B R : BArray1728.t) (I : int) : 0 <= I < 144 => bnd A => bnd B =>
  bmall A B R (2 * I) =>
  bmall A B (bm3 (bm3 R A B (6 * I) (ztab (144 + I))) A B (6 * I + 3) (- ztab (144 + I))) (2 * (I + 1)).
proof.
move=> HI HA HB Hall k Hk.
have Hz := ztab_range (144 + I) _; first smt().
have Hnz : -3457 < W16.to_sint (- ztab (144 + I)) < 3457 by rewrite negE //; smt().
pose R1 := bm3 R A B (6 * I) (ztab (144 + I)).
have F2 : forall j, j <> 6 * I + 3 => j <> 6 * I + 4 => j <> 6 * I + 5 =>
  observe (bm3 R1 A B (6 * I + 3) (- ztab (144 + I))) j = observe R1 j.
+ by move=> j J0 J1 J2; apply bm3_frame; smt().
have F1 : forall j, j <> 6 * I => j <> 6 * I + 1 => j <> 6 * I + 2 => observe R1 j = observe R j.
+ by move=> j J0 J1 J2; apply bm3_frame; smt().
case (k < 2 * I) => Hlt.
+ have Hb := Hall k _; first smt().
  apply (bmok_frame A B R); last exact Hb.
  - by rewrite F2 1..3:/# F1 1..3:/#.
  - by rewrite F2 1..3:/# F1 1..3:/#.
  by rewrite F2 1..3:/# F1 1..3:/#.
case (k = 2 * I) => Ek.
+ have Zk : zw k = ztab (144 + I).
  - by rewrite /zw Ek ifT 1:/# (_ : 2 * I %/ 2 = I) 1:/#.
  rewrite Zk (_ : 3 * k = 6 * I) 1:/#.
  apply (bmok_frame A B R1).
  - by rewrite F2 1..3:/#.
  - by rewrite F2 1..3:/#.
  - by rewrite F2 1..3:/#.
  by apply bm3_ok => //; smt().
have Ek1 : k = 2 * I + 1 by smt().
have Zk : zw k = - ztab (144 + I).
+ by rewrite /zw Ek1 ifF 1:/# (_ : (2 * I + 1) %/ 2 = I) 1:/#.
rewrite Zk (_ : 3 * k = 6 * I + 3) 1:/#.
by apply bm3_ok => //; smt().
qed.

lemma w64_mul6 (i : W64.t) : W64.to_uint i < 144 => W64.to_uint (i * W64.of_int 6) = 6 * W64.to_uint i.
proof. by move=> H; rewrite W64.to_uintM_small uint_small //; smt(W64.to_uint_cmp). qed.

lemma basemul_functional (A B : BArray1728.t) : bnd A => bnd B =>
  hoare [H2Target.M._poly_basemul : ap = A /\ bp = B ==> bmall A B res 288].
proof.
move=> HA HB.
proc.
while (ap = A /\ bp = B /\ zetasp = ztable /\ 0 <= W64.to_uint i <= 144 /\ bmall A B rp (2 * W64.to_uint i)).
+ exists* rp, i; elim* => R I.
  conseq (_ : rp = R /\ i = I /\ ap = A /\ bp = B /\ zetasp = ztable /\ W64.to_uint I < 144 ==>
              rp = bm3 (bm3 R A B (6 * W64.to_uint I) (ztab (144 + W64.to_uint I))) A B
                     (6 * W64.to_uint I + 3) (- ztab (144 + W64.to_uint I)) /\ i = I + W64.one).
  - move=> &hr [[-> ->] [#] -> -> -> H0 H1 Hall Hlt].
    by move: Hlt; rewrite ultE uint_small; smt().
  - move=> &hr [[-> ->] [#] -> -> -> H0 H1 Hall Hlt] i0 rp0 [-> ->].
    have Hi : W64.to_uint i{hr} < 144 by move: Hlt; rewrite ultE uint_small; smt().
    rewrite w64_inc 1:/# /=.
    split; first smt().
    by apply (bm_step A B rp{hr} (W64.to_uint i{hr}) _ HA HB Hall); smt().
  inline *.
  wp; skip => /> HI.
  have E6 := w64_mul6 I HI.
  have E1 : W64.to_uint (I * W64.of_int 6 + W64.one) = 6 * W64.to_uint I + 1 by rewrite w64_inc E6 /#.
  have E2 : W64.to_uint (I * W64.of_int 6 + W64.of_int 2) = 6 * W64.to_uint I + 2 by rewrite w64_add // E6 /#.
  have E3 : W64.to_uint (I * W64.of_int 6 + W64.of_int 3) = 6 * W64.to_uint I + 3 by rewrite w64_add // E6 /#.
  have E4 : W64.to_uint (I * W64.of_int 6 + W64.of_int 3 + W64.one) = 6 * W64.to_uint I + 4 by rewrite w64_inc E3 /#.
  have E5 : W64.to_uint (I * W64.of_int 6 + W64.of_int 3 + W64.of_int 2) = 6 * W64.to_uint I + 5 by rewrite w64_add // E3 /#.
  have Ej : W64.to_uint (I + W64.of_int 144) = W64.to_uint I + 144 by rewrite w64_add /#.
  have Hr : 0 <= W64.to_uint I + 144 < 288 by smt(W64.to_uint_cmp).
  rewrite E4 E5 E3 E1 E2 E6 Ej ztable_eq (ztab_eq (W64.to_uint I + 144) Hr).
  rewrite /bm3 /bv0 /bv1 /bv2 /bu0 /bu1 /bw /g /montgomery_reduce /mul_i16 /=.
  by rewrite (addzC 144).
wp; skip => &hr [-> ->].
split.
+ split; first done.
  split; first done.
  split; first by rewrite ztable_eq.
  split; first by rewrite uint_small.
  by move=> k; rewrite uint_small //; smt().
move=> i rp Hexit [#] _ _ _ H0 H1 Hall.
have Ei : W64.to_uint i = 144 by move: Hexit; rewrite ultE uint_small; smt().
by move: Hall; rewrite Ei.
qed.
