(* M22 H3: quartic base multiplication of the NTRU+1152 translation. Each output
   block (4 coefficients at 4k) is the product of the input blocks modulo
   X^4 - decode(zw k), with zw k = +-zetas[144 + k/2]. Montgomery helpers as in M21 H2Basemul. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3Arithmetic H3Common PolynomialBlock MixedInverse.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require import H3ForwardRadix3.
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

(* the four output words of one block, in the operation order of the code *)
op g (X : BArray2304.t) (j : int) = BArray2304.get16 X j.
op bu0 (A B : BArray2304.t) (o : int) =
  montgomery_reduce (mul_i16 (g A (o + 1)) (g B (o + 3)) + mul_i16 (g A (o + 2)) (g B (o + 2)) + mul_i16 (g A (o + 3)) (g B (o + 1))).
op bu1 (A B : BArray2304.t) (o : int) =
  montgomery_reduce (mul_i16 (g A (o + 2)) (g B (o + 3)) + mul_i16 (g A (o + 3)) (g B (o + 2))).
op bu2 (A B : BArray2304.t) (o : int) = montgomery_reduce (mul_i16 (g A (o + 3)) (g B (o + 3))).
op bv0 (A B : BArray2304.t) (o : int) (z : W16.t) =
  montgomery_reduce (mul_i16 (bu0 A B o) z + mul_i16 (g A o) (g B o)).
op bv1 (A B : BArray2304.t) (o : int) (z : W16.t) =
  montgomery_reduce (mul_i16 (bu1 A B o) z + mul_i16 (g A o) (g B (o + 1)) + mul_i16 (g A (o + 1)) (g B o)).
op bv2 (A B : BArray2304.t) (o : int) (z : W16.t) =
  montgomery_reduce (mul_i16 (bu2 A B o) z + mul_i16 (g A o) (g B (o + 2)) + mul_i16 (g A (o + 1)) (g B (o + 1)) + mul_i16 (g A (o + 2)) (g B o)).
op bv3 (A B : BArray2304.t) (o : int) =
  montgomery_reduce (mul_i16 (g A o) (g B (o + 3)) + mul_i16 (g A (o + 1)) (g B (o + 2)) + mul_i16 (g A (o + 2)) (g B (o + 1)) + mul_i16 (g A (o + 3)) (g B o)).
op bw (x : W16.t) = montgomery_reduce (mul_i16 x (W16.of_int 867)).

op bm4 (R A B : BArray2304.t) (o : int) (z : W16.t) =
  BArray2304.set16 (BArray2304.set16 (BArray2304.set16 (BArray2304.set16 R o (bw (bv0 A B o z)))
    (o + 1) (bw (bv1 A B o z))) (o + 2) (bw (bv2 A B o z))) (o + 3) (bw (bv3 A B o)).

op [opaque] bmok (A B R : BArray2304.t) (o : int) (z : W16.t) =
  -3457 <= observe R o < 3457 /\ -3457 <= observe R (o + 1) < 3457 /\
  -3457 <= observe R (o + 2) < 3457 /\ -3457 <= observe R (o + 3) < 3457 /\
  (observe R o - (observe A o * observe B o +
     decode z * (observe A (o + 1) * observe B (o + 3) + observe A (o + 2) * observe B (o + 2) + observe A (o + 3) * observe B (o + 1)))) %% 3457 = 0 /\
  (observe R (o + 1) - (observe A o * observe B (o + 1) + observe A (o + 1) * observe B o +
     decode z * (observe A (o + 2) * observe B (o + 3) + observe A (o + 3) * observe B (o + 2)))) %% 3457 = 0 /\
  (observe R (o + 2) - (observe A o * observe B (o + 2) + observe A (o + 1) * observe B (o + 1) + observe A (o + 2) * observe B o +
     decode z * (observe A (o + 3) * observe B (o + 3)))) %% 3457 = 0 /\
  (observe R (o + 3) - (observe A o * observe B (o + 3) + observe A (o + 1) * observe B (o + 2) +
     observe A (o + 2) * observe B (o + 1) + observe A (o + 3) * observe B o)) %% 3457 = 0.

lemma prodb (x y : int) : -1728 <= x <= 1728 => -1728 <= y <= 1728 => -2985984 <= x * y <= 2985984.
proof.
move=> Hx Hy.
have : `|x * y| <= 1728 * 1728 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
by rewrite ler_norml; smt().
qed.

lemma prodq (x y : int) : -3457 <= x < 3457 => -3457 < y < 3457 => -11951849 <= x * y <= 11951849.
proof.
move=> Hx Hy.
have : `|x * y| <= 3457 * 3457 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
by rewrite ler_norml; smt().
qed.

lemma wspec (x : W16.t) : -3457 <= W16.to_sint x < 3457 =>
  -3457 <= W16.to_sint (bw x) < 3457 /\ (W16.to_sint (bw x) - 867 * W16.to_sint x * 2775) %% 3457 = 0.
proof.
move=> Hx.
have Ew : bw x = mont (W16.to_sint x * 867) by rewrite /bw /mont mulE W16.of_sintK /W16.smod.
have [Wb Wc] := mont_spec (W16.to_sint x * 867) _; first smt().
rewrite Ew; split; first exact Wb.
by move: Wc; rewrite (_ : W16.to_sint (mont (W16.to_sint x * 867)) - W16.to_sint x * 867 * 2775 =
     W16.to_sint (mont (W16.to_sint x * 867)) - 867 * W16.to_sint x * 2775) 1:#ring.
qed.

lemma bm4_values (A B : BArray2304.t) (o : int) (z : W16.t) :
  0 <= o => o + 3 < 1152 => bnd A => bnd B => -3457 < W16.to_sint z < 3457 =>
  let a0 = observe A o in let a1 = observe A (o + 1) in let a2 = observe A (o + 2) in let a3 = observe A (o + 3) in
  let b0 = observe B o in let b1 = observe B (o + 1) in let b2 = observe B (o + 2) in let b3 = observe B (o + 3) in
  -3457 <= W16.to_sint (bw (bv0 A B o z)) < 3457 /\ -3457 <= W16.to_sint (bw (bv1 A B o z)) < 3457 /\
  -3457 <= W16.to_sint (bw (bv2 A B o z)) < 3457 /\ -3457 <= W16.to_sint (bw (bv3 A B o)) < 3457 /\
  (W16.to_sint (bw (bv0 A B o z)) - (a0 * b0 + decode z * (a1 * b3 + a2 * b2 + a3 * b1))) %% 3457 = 0 /\
  (W16.to_sint (bw (bv1 A B o z)) - (a0 * b1 + a1 * b0 + decode z * (a2 * b3 + a3 * b2))) %% 3457 = 0 /\
  (W16.to_sint (bw (bv2 A B o z)) - (a0 * b2 + a1 * b1 + a2 * b0 + decode z * (a3 * b3))) %% 3457 = 0 /\
  (W16.to_sint (bw (bv3 A B o)) - (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)) %% 3457 = 0.
proof.
move=> Ho Ho3 HA HB Hz /=.
have A0 := HA o _; first smt(). have A1 := HA (o + 1) _; first smt().
have A2 := HA (o + 2) _; first smt(). have A3 := HA (o + 3) _; first smt().
have B0 := HB o _; first smt(). have B1 := HB (o + 1) _; first smt().
have B2 := HB (o + 2) _; first smt(). have B3 := HB (o + 3) _; first smt().
move: A0 A1 A2 A3 B0 B1 B2 B3; rewrite /observe -/(g A o) -/(g A (o + 1)) -/(g A (o + 2)) -/(g A (o + 3))
  -/(g B o) -/(g B (o + 1)) -/(g B (o + 2)) -/(g B (o + 3)).
pose a0 := W16.to_sint (g A o). pose a1 := W16.to_sint (g A (o + 1)).
pose a2 := W16.to_sint (g A (o + 2)). pose a3 := W16.to_sint (g A (o + 3)).
pose b0 := W16.to_sint (g B o). pose b1 := W16.to_sint (g B (o + 1)).
pose b2 := W16.to_sint (g B (o + 2)). pose b3 := W16.to_sint (g B (o + 3)).
move=> A0 A1 A2 A3 B0 B1 B2 B3.
have Eu0 : bu0 A B o = mont (a1 * b3 + a2 * b2 + a3 * b1) by rewrite /bu0 /mont !mulE !W32.of_intD.
have Eu1 : bu1 A B o = mont (a2 * b3 + a3 * b2) by rewrite /bu1 /mont !mulE W32.of_intD.
have Eu2 : bu2 A B o = mont (a3 * b3) by rewrite /bu2 /mont !mulE.
have [U0b U0c] := mont_spec (a1 * b3 + a2 * b2 + a3 * b1) _.
+ by have := prodb a1 b3 A1 B3; have := prodb a2 b2 A2 B2; have := prodb a3 b1 A3 B1; smt().
have [U1b U1c] := mont_spec (a2 * b3 + a3 * b2) _; first by have := prodb a2 b3 A2 B3; have := prodb a3 b2 A3 B2; smt().
have [U2b U2c] := mont_spec (a3 * b3) _; first by have := prodb a3 b3 A3 B3; smt().
move: U0b U0c U1b U1c U2b U2c; rewrite -Eu0 -Eu1 -Eu2 => U0b U0c U1b U1c U2b U2c.
pose u0 := W16.to_sint (bu0 A B o). pose u1 := W16.to_sint (bu1 A B o). pose u2 := W16.to_sint (bu2 A B o).
pose zz := W16.to_sint z.
have Ev0 : bv0 A B o z = mont (u0 * zz + a0 * b0) by rewrite /bv0 /mont !mulE W32.of_intD.
have Ev1 : bv1 A B o z = mont (u1 * zz + a0 * b1 + a1 * b0) by rewrite /bv1 /mont !mulE !W32.of_intD.
have Ev2 : bv2 A B o z = mont (u2 * zz + a0 * b2 + a1 * b1 + a2 * b0) by rewrite /bv2 /mont !mulE !W32.of_intD.
have Ev3 : bv3 A B o = mont (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) by rewrite /bv3 /mont !mulE !W32.of_intD.
have [V0b V0c] := mont_spec (u0 * zz + a0 * b0) _.
+ by have := prodq u0 zz U0b Hz; have := prodb a0 b0 A0 B0; smt().
have [V1b V1c] := mont_spec (u1 * zz + a0 * b1 + a1 * b0) _.
+ by have := prodq u1 zz U1b Hz; have := prodb a0 b1 A0 B1; have := prodb a1 b0 A1 B0; smt().
have [V2b V2c] := mont_spec (u2 * zz + a0 * b2 + a1 * b1 + a2 * b0) _.
+ by have := prodq u2 zz U2b Hz; have := prodb a0 b2 A0 B2; have := prodb a1 b1 A1 B1; have := prodb a2 b0 A2 B0; smt().
have [V3b V3c] := mont_spec (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) _.
+ by have := prodb a0 b3 A0 B3; have := prodb a1 b2 A1 B2; have := prodb a2 b1 A2 B1; have := prodb a3 b0 A3 B0; smt().
move: V0b V0c V1b V1c V2b V2c V3b V3c; rewrite -Ev0 -Ev1 -Ev2 -Ev3 => V0b V0c V1b V1c V2b V2c V3b V3c.
have [W0b W0c] := wspec _ V0b. have [W1b W1c] := wspec _ V1b.
have [W2b W2c] := wspec _ V2b. have [W3b W3c] := wspec _ V3b.
have Ed : (decode z - zz * 2775) %% 3457 = 0 by rewrite /decode; apply sub0; rewrite modz_mod.
split; first exact W0b. split; first exact W1b. split; first exact W2b. split; first exact W3b.
split; first by have := mred _ _ _ _ (a0 * b0) _ _ W0c V0c U0c Ed.
split.
+ move: V1c; rewrite (_ : u1 * zz + a0 * b1 + a1 * b0 = u1 * zz + (a0 * b1 + a1 * b0)) 1:#ring => V1c.
  by have := mred _ _ _ _ (a0 * b1 + a1 * b0) _ _ W1c V1c U1c Ed.
split.
+ move: V2c; rewrite (_ : u2 * zz + a0 * b2 + a1 * b1 + a2 * b0 = u2 * zz + (a0 * b2 + a1 * b1 + a2 * b0)) 1:#ring => V2c.
  by have := mred _ _ _ _ (a0 * b2 + a1 * b1 + a2 * b0) _ _ W2c V2c U2c Ed.
by have := mred0 _ _ (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) W3c V3c.
qed.

(* ---- one block write ---- *)
lemma bm4_get (R A B : BArray2304.t) (o : int) (z : W16.t) : 0 <= o => o + 3 < 1152 =>
  BArray2304.get16 (bm4 R A B o z) o = bw (bv0 A B o z) /\
  BArray2304.get16 (bm4 R A B o z) (o + 1) = bw (bv1 A B o z) /\
  BArray2304.get16 (bm4 R A B o z) (o + 2) = bw (bv2 A B o z) /\
  BArray2304.get16 (bm4 R A B o z) (o + 3) = bw (bv3 A B o).
proof.
move=> H0 H3; rewrite /bm4.
split; first by rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/#.
split; first by rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/#.
split; first by rewrite get_set16 1:/# ifF 1:/# get_set16 1:/#.
by rewrite get_set16 1:/#.
qed.

lemma bm4_frame (R A B : BArray2304.t) (o : int) (z : W16.t) (j : int) : 0 <= o => o + 3 < 1152 =>
  j <> o => j <> o + 1 => j <> o + 2 => j <> o + 3 => observe (bm4 R A B o z) j = observe R j.
proof. by move=> H0 H3 J0 J1 J2 J3; rewrite /observe /bm4 !get_set16 1..4:/# ifF 1:/# ifF 1:/# ifF 1:/# ifF 1:/#. qed.

lemma bm4_ok (R A B : BArray2304.t) (o : int) (z : W16.t) :
  0 <= o => o + 3 < 1152 => bnd A => bnd B => -3457 < W16.to_sint z < 3457 => bmok A B (bm4 R A B o z) o z.
proof.
move=> H0 H3 HA HB Hz.
have [G0 [G1 [G2 G3]]] := bm4_get R A B o z H0 H3.
have := bm4_values A B o z H0 H3 HA HB Hz.
by rewrite /bmok /observe G0 G1 G2 G3 /=.
qed.

lemma bmok_frame (A B R R' : BArray2304.t) (o : int) (z : W16.t) :
  observe R' o = observe R o => observe R' (o + 1) = observe R (o + 1) =>
  observe R' (o + 2) = observe R (o + 2) => observe R' (o + 3) = observe R (o + 3) =>
  bmok A B R o z => bmok A B R' o z.
proof. by rewrite /bmok => -> -> -> ->. qed.

op zw (k : int) : W16.t = if k %% 2 = 0 then ztab (144 + k %/ 2) else - ztab (144 + k %/ 2).

op bmall (A B R : BArray2304.t) (n : int) = forall k, 0 <= k < n => bmok A B R (4 * k) (zw k).

lemma negE (z : W16.t) : -3457 < W16.to_sint z < 3457 => W16.to_sint (- z) = - W16.to_sint z.
proof.
move=> Hz.
have Z0 : W16.to_sint W16.zero = 0 by rewrite W16.to_sintE /W16.smod.
have E := subE W16.zero z _; first by rewrite Z0; smt().
by move: E; rewrite Z0 /=.
qed.

lemma bm_step (A B R : BArray2304.t) (I : int) : 0 <= I < 144 => bnd A => bnd B =>
  bmall A B R (2 * I) =>
  bmall A B (bm4 (bm4 R A B (8 * I) (ztab (144 + I))) A B (8 * I + 4) (- ztab (144 + I))) (2 * (I + 1)).
proof.
move=> HI HA HB Hall k Hk.
have Hz := ztab_range (144 + I) _; first smt().
have Hnz : -3457 < W16.to_sint (- ztab (144 + I)) < 3457 by rewrite negE //; smt().
pose R1 := bm4 R A B (8 * I) (ztab (144 + I)).
have F2 : forall j, j <> 8 * I + 4 => j <> 8 * I + 5 => j <> 8 * I + 6 => j <> 8 * I + 7 =>
  observe (bm4 R1 A B (8 * I + 4) (- ztab (144 + I))) j = observe R1 j.
+ by move=> j J0 J1 J2 J3; apply bm4_frame; smt().
have F1 : forall j, j <> 8 * I => j <> 8 * I + 1 => j <> 8 * I + 2 => j <> 8 * I + 3 => observe R1 j = observe R j.
+ by move=> j J0 J1 J2 J3; apply bm4_frame; smt().
case (k < 2 * I) => Hlt.
+ have Hb := Hall k _; first smt().
  apply (bmok_frame A B R); last exact Hb.
  - by rewrite F2 1..4:/# F1 1..4:/#.
  - by rewrite F2 1..4:/# F1 1..4:/#.
  - by rewrite F2 1..4:/# F1 1..4:/#.
  by rewrite F2 1..4:/# F1 1..4:/#.
case (k = 2 * I) => Ek.
+ have Zk : zw k = ztab (144 + I).
  - by rewrite /zw Ek ifT 1:/# (_ : 2 * I %/ 2 = I) 1:/#.
  rewrite Zk (_ : 4 * k = 8 * I) 1:/#.
  apply (bmok_frame A B R1).
  - by rewrite F2 1..4:/#.
  - by rewrite F2 1..4:/#.
  - by rewrite F2 1..4:/#.
  - by rewrite F2 1..4:/#.
  by apply bm4_ok => //; smt().
have Ek1 : k = 2 * I + 1 by smt().
have Zk : zw k = - ztab (144 + I).
+ by rewrite /zw Ek1 ifF 1:/# (_ : (2 * I + 1) %/ 2 = I) 1:/#.
rewrite Zk (_ : 4 * k = 8 * I + 4) 1:/#.
by apply bm4_ok => //; smt().
qed.

lemma w64_mul8 (i : W64.t) : W64.to_uint i < 144 => W64.to_uint (i * W64.of_int 8) = 8 * W64.to_uint i.
proof. by move=> H; rewrite W64.to_uintM_small uint_small //; smt(W64.to_uint_cmp). qed.

lemma basemul_functional (A B : BArray2304.t) : bnd A => bnd B =>
  hoare [H3Target.M._poly_basemul : ap = A /\ bp = B ==> bmall A B res 288].
proof.
move=> HA HB.
proc.
while (ap = A /\ bp = B /\ zetasp = ztable /\ 0 <= W64.to_uint i <= 144 /\ bmall A B rp (2 * W64.to_uint i)).
+ exists* rp, i; elim* => R I.
  conseq (_ : rp = R /\ i = I /\ ap = A /\ bp = B /\ zetasp = ztable /\ W64.to_uint I < 144 ==>
              rp = bm4 (bm4 R A B (8 * W64.to_uint I) (ztab (144 + W64.to_uint I))) A B
                     (8 * W64.to_uint I + 4) (- ztab (144 + W64.to_uint I)) /\ i = I + W64.one).
  - move=> &hr [[-> ->] [#] -> -> -> H0 H1 Hall Hlt].
    by move: Hlt; rewrite ultE uint_small; smt().
  - move=> &hr [[-> ->] [#] -> -> -> H0 H1 Hall Hlt] i0 rp0 [-> ->].
    have Hi : W64.to_uint i{hr} < 144 by move: Hlt; rewrite ultE uint_small; smt().
    rewrite w64_inc 1:/# /=.
    split; first smt().
    by apply (bm_step A B rp{hr} (W64.to_uint i{hr}) _ HA HB Hall); smt().
  inline *.
  wp; skip => /> HI.
  have E8 := w64_mul8 I HI.
  have E1 : W64.to_uint (I * W64.of_int 8 + W64.one) = 8 * W64.to_uint I + 1 by rewrite w64_inc E8 /#.
  have E2 : W64.to_uint (I * W64.of_int 8 + W64.of_int 2) = 8 * W64.to_uint I + 2 by rewrite w64_add // E8 /#.
  have E3 : W64.to_uint (I * W64.of_int 8 + W64.of_int 3) = 8 * W64.to_uint I + 3 by rewrite w64_add // E8 /#.
  have E4 : W64.to_uint (I * W64.of_int 8 + W64.of_int 4) = 8 * W64.to_uint I + 4 by rewrite w64_add // E8 /#.
  have E5 : W64.to_uint (I * W64.of_int 8 + W64.of_int 4 + W64.one) = 8 * W64.to_uint I + 5 by rewrite w64_inc E4 /#.
  have E6 : W64.to_uint (I * W64.of_int 8 + W64.of_int 4 + W64.of_int 2) = 8 * W64.to_uint I + 6 by rewrite w64_add // E4 /#.
  have E7 : W64.to_uint (I * W64.of_int 8 + W64.of_int 4 + W64.of_int 3) = 8 * W64.to_uint I + 7 by rewrite w64_add // E4 /#.
  have Ej : W64.to_uint (I + W64.of_int 144) = W64.to_uint I + 144 by rewrite w64_add /#.
  have Hr : 0 <= W64.to_uint I + 144 < 288 by smt(W64.to_uint_cmp).
  rewrite E5 E6 E7 E4 E1 E2 E3 E8 Ej ztable_eq (ztab_eq (W64.to_uint I + 144) Hr).
  rewrite /bm4 /bv0 /bv1 /bv2 /bv3 /bu0 /bu1 /bu2 /bw /g /montgomery_reduce /mul_i16 /=.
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
