(* M22 H3 (stride port of M21 H2): NTRU+1152 inverse polynomial endpoint on the extracted _poly_invntt.
   The input holds, for every cubic leaf k < 288, the three coefficients of
   coeff mod (X^3 - leaf k) (stride-3 components); the output is coeff itself
   (total scale 2^4 * 3^2 * 2 * n^-1 = 1 mod 3457), centred.
   Frozen core used unchanged: ScaledInverseAlgebra.scaled_stage_cancel,
   MixedInverse.ternary_cancel / split_cancel, StridedRemainder, PolynomialBlock. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray2304 H3Target PolynomialBlock StridedRemainder MixedInverse Radix2ButterflyAlgebra ScaledInverseAlgebra.
require import H3Arithmetic H3Common H3ForwardStage1 H3ForwardRadix3 H3InverseRadix2 H3InverseRadix3 H3InverseFinal H3InverseFull.
require import H2LeafPoints H3ZdecBridge H3TableBridge H3VirtualForward H3InverseCerts.
import Ring.IntID IntOrder.

op input_residues (A : BArray2304.t) (coeff : int -> int) =
  forall k r, 0 <= k < 288 => 0 <= r < 4 =>
    observe A (4 * k + r) %% 3457 = component_eval coeff 0 288 4 r (leaf k) %% 3457.

op coefficient_result (coeff : int -> int) (out : BArray2304.t) =
  forall i, 0 <= i < 1152 => -3457 <= observe out i < 3457 /\ observe out i %% 3457 = coeff i %% 3457.

lemma omega2734 : decode omega = 2734 by rewrite /decode /omega W16.of_sintK /W16.smod.

lemma ilay2_stage (X Y : BArray2304.t) (s kinv cnt : int) :
  0 <= kinv - cnt + 1 => kinv < 288 =>
  ilay2 X Y s kinv cnt => inverse_stage 3457 1 s cnt (fun b => - zdec (kinv - b)) (observe X) (observe Y).
proof.
move=> Hk0 Hk1 H b i Hb Hi /=.
have := H b i Hb Hi; rewrite /ir2ok => [#] _ _ _ _ P.
move: P; rewrite (ztab_dec (kinv - b)) 1:/#.
by rewrite (_ : 2 * s * b + i + s = 2 * s * b + s + i) 1:#ring.
qed.

lemma bin_stage (a c : int -> int) (X Y : BArray2304.t) (s k0 kinv cnt S : int) :
  0 < s => 2 * s * cnt = 1152 => 0 <= kinv - cnt + 1 => kinv < 288 =>
  unit_stage_certificate 3457 cnt (fun b => zdec (k0 + b)) (fun b => - zdec (kinv - b)) =>
  p2rel a c s k0 cnt => ilay2 X Y s kinv cnt =>
  eqmod 3457 (scale S c) (observe X) 1152 => eqmod 3457 (scale (2 * S) a) (observe Y) 1152.
proof.
move=> Hs Hn Hk0 Hk1 Hc Hrel Hlay Heq.
have := scaled_stage_cancel 3457 S s cnt (fun b => zdec (k0 + b)) (fun b => - zdec (kinv - b))
  a c (observe X) (observe Y) Hs Hc Hrel (ilay2_stage X Y s kinv cnt Hk0 Hk1 Hlay) _.
+ by rewrite Hn.
by rewrite Hn.
qed.

lemma tern_stage (a c : int -> int) (X Y : BArray2304.t) (s k0 kinv cnt S : int) :
  0 < s => 3 * s * cnt = 1152 =>
  (forall b, 0 <= b < cnt => 0 <= kinv - 2 * b - 1 /\ kinv - 2 * b < 288) =>
  (forall b, 0 <= b < cnt => (zdec (kinv - 2 * b - 1) * 2734 * 2734 * zdec (k0 + 2 * b) - 1) %% 3457 = 0 /\
                             (zdec (kinv - 2 * b) * 2734 * zdec (k0 + 2 * b + 1) - 1) %% 3457 = 0) =>
  p3rel a c s k0 cnt => ilay3 X Y s kinv cnt =>
  eqmod 3457 (scale S c) (observe X) 1152 => eqmod 3457 (scale (3 * S) a) (observe Y) 1152.
proof.
move=> Hs Hn Hrng Hcert Hrel Hlay Heq j Hj.
have H3 : 0 < 3 * s by smt().
have Ej : j = j %/ (3 * s) * (3 * s) + j %% (3 * s) by apply divz_eq.
have Hb : 0 <= j %/ (3 * s) < cnt.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hu : 0 <= j %% (3 * s) < 3 * s by smt(modz_ge0 ltz_pmod).
have Eu : j %% (3 * s) = j %% (3 * s) %/ s * s + j %% (3 * s) %% s by apply divz_eq.
have Ht : 0 <= j %% (3 * s) %/ s < 3.
+ by split; [apply divz_ge0 => /# | move=> _; rewrite ltz_divLR // /#].
have Hi : 0 <= j %% (3 * s) %% s < s by smt(modz_ge0 ltz_pmod).
pose b := j %/ (3 * s).
pose i := j %% (3 * s) %% s.
pose t := j %% (3 * s) %/ s.
have Ejj : j = 3 * s * b + i + s * t by rewrite /b /i /t {1}Ej {1}Eu; ring.
have Lb0 : 0 <= 3 * s * b by apply mulr_ge0; smt().
have Lb : 3 * s * b + 3 * s <= 1152.
+ rewrite -Hn (_ : 3 * s * b + 3 * s = 3 * s * (b + 1)) 1:#ring.
  by apply ler_wpmul2l; smt().
have [R0 R1] := Hrng b Hb.
have [C1 C2] := Hcert b Hb.
have Hf := Hrel b i Hb Hi.
have := Hlay b i Hb Hi; rewrite /ir3ok => [#] _ _ _ _ _ _ Hinv.
move: Hinv; rewrite omega2734 (ztab_dec (kinv - 2 * b - 1)) 1:/# (ztab_dec (kinv - 2 * b)) 1:/# => Hinv.
have E0 := Heq (3 * s * b + i) _; first by clear Heq Hrel Hlay Hcert Hrng Hinv Hf; smt().
have E1 := Heq (3 * s * b + i + s) _; first by clear Heq Hrel Hlay Hcert Hrng Hinv Hf; smt().
have E2 := Heq (3 * s * b + i + 2 * s) _; first by clear Heq Hrel Hlay Hcert Hrng Hinv Hf; smt().
move: E0 E1 E2; rewrite /scale /= => E0 E1 E2.
have [T0 [T1 T2]] := ternary_cancel 3457 (zdec (k0 + 2 * b)) (zdec (k0 + 2 * b + 1)) 2734
  (zdec (kinv - 2 * b - 1)) (zdec (kinv - 2 * b)) S
  (a (3 * s * b + i)) (a (3 * s * b + i + s)) (a (3 * s * b + i + 2 * s))
  (c (3 * s * b + i)) (c (3 * s * b + i + s)) (c (3 * s * b + i + 2 * s))
  (observe X (3 * s * b + i)) (observe X (3 * s * b + i + s)) (observe X (3 * s * b + i + 2 * s))
  (observe Y (3 * s * b + i)) (observe Y (3 * s * b + i + s)) (observe Y (3 * s * b + i + 2 * s))
  _ C1 C2 Hf _ _ _ Hinv.
+ done.
+ by rewrite -E0.
+ by rewrite -E1.
+ by rewrite -E2.
rewrite /scale Ejj /=.
case (t = 0) => T.
+ by rewrite T /= T0.
case (t = 1) => T'.
+ by rewrite T' /= T1.
have -> : t = 2 by smt().
by rewrite /= (_ : 3 * s * b + i + s * 2 = 3 * s * b + i + 2 * s) 1:#ring T2.
qed.

lemma fin_split (coeff : int -> int) (X Y : BArray2304.t) :
  finall X Y => eqmod 3457 (scale 144 (tr1 coeff)) (observe X) 1152 =>
  forall i, 0 <= i < 1152 => observe Y i %% 3457 = coeff i %% 3457.
proof.
move=> Hf Heq.
have [Dk [Dn Dn2]] : decode fkk = 1634 /\ decode fnn = 3445 /\ decode fn2 = 3433.
+ by rewrite /decode /fkk /fnn /fn2 !W16.of_sintK /W16.smod.
have Hk : forall k, 0 <= k < 576 =>
  observe Y k %% 3457 = coeff k %% 3457 /\ observe Y (k + 576) %% 3457 = coeff (k + 576) %% 3457.
+ move=> k Hk.
  have := Hf k Hk; rewrite /fin_ok Dk Dn Dn2 => [#] _ _ _ _ O0 O1.
  have S := vs1_rel coeff k Hk.
  rewrite -tr1E in S.
  have E0 := Heq k _; first smt().
  have E1 := Heq (k + 576) _; first smt().
  move: E0 E1; rewrite /scale => E0 E1.
  have [R0 R1] := split_cancel 3457 (zdec 1) (1 - zdec 1) 1634 3445 3433 144
    (coeff k) (coeff (k + 576)) (tr1 coeff k) (tr1 coeff (k + 576))
    (observe X k) (observe X (k + 576)) (1634 * (observe X k - observe X (k + 576)))
    (observe Y k) (observe Y (k + 576)) _ _ _ S _ _ _ O0 O1.
  - by rewrite (_ : zdec 1 + (1 - zdec 1) - 1 = 0) 1:#ring.
  - by rewrite zdec1.
  - done.
  - by rewrite E0.
  - by rewrite E1.
  - done.
  rewrite R0 R1.
  have -> : 2 * 3445 * 144 * coeff k = coeff k + (287 * coeff k) * 3457 by ring.
  have -> : 2 * 3445 * 144 * coeff (k + 576) = coeff (k + 576) + (287 * coeff (k + 576)) * 3457 by ring.
  by rewrite !modzMDr.
move=> i Hi.
case (i < 576) => Hlt; first by have [-> _] := Hk i _; [smt() | done].
have [_ H] := Hk (i - 576) _; first smt().
by move: H; rewrite (_ : i - 576 + 576 = i) 1:#ring.
qed.

lemma inv7_polynomial (A B1 B2 B3 B4 B5 B6 R : BArray2304.t) (coeff : int -> int) :
  inv7 A B1 B2 B3 B4 B5 B6 R => input_residues A coeff => coefficient_result coeff R.
proof.
move=> [L1 [L2 [L3 [L4 [L5 [L6 Lf]]]]]] Hres.
have [S1 [T2 [T3 [B4r [B5r [B6r B7r]]]]]] := trace_rel coeff.
have H0 : eqmod 3457 (scale 1 (tr7 coeff)) (observe A) 1152.
+ rewrite scale_one => i Hi.
  have Hk : 0 <= i %/ 4 < 288 by smt().
  have Hr : 0 <= i %% 4 < 4 by smt().
  have Ei : 4 * (i %/ 4) + i %% 4 = i by have := divz_eq i 4; smt().
  have E := trace_residue coeff (i %/ 4) (i %% 4) Hk Hr.
  have Rs := Hres (i %/ 4) (i %% 4) Hk Hr.
  by move: E Rs; rewrite Ei => -> ->.
have H1 := bin_stage _ _ A B1 4 144 287 144 1 _ _ _ _ ucert3 B7r L1 H0; 1..4: done.
have H2 := bin_stage _ _ B1 B2 8 72 143 72 2 _ _ _ _ ucert6 B6r L2 H1; 1..4: done.
have H3 := bin_stage _ _ B2 B3 16 36 71 36 4 _ _ _ _ ucert12 B5r L3 H2; 1..4: done.
have H4 := bin_stage _ _ B3 B4 32 18 35 18 8 _ _ _ _ ucert24 B4r L4 H3; 1..4: done.
have H5 := tern_stage _ _ B4 B5 64 6 17 6 16 _ _ _ tcert48 T3 L5 H4; 1..3: smt().
have H6 := tern_stage _ _ B5 B6 192 2 5 2 48 _ _ _ tcert144 T2 L6 H5; 1..3: smt().
have Hfin := fin_split coeff B6 R Lf H6.
move=> i Hi.
split; last exact (Hfin i Hi).
case (i < 576) => Hlt.
+ by have := Lf i _; [smt() | rewrite /fin_ok => [#] *].
have := Lf (i - 576) _; first smt().
by rewrite /fin_ok (_ : i - 576 + 576 = i) 1:#ring => [#] *.
qed.

