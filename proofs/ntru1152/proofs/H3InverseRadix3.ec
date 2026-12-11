(* M22 H3 (ported by port_h3.py from M21 H2) adapter: inverse radix-3 layer of the H2 translation (generic step s),
   in the MixedInverse.tinv form (y1 = decode zeta0, y2 = decode zeta1). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3Arithmetic H3Common PolynomialBlock MixedInverse.
require import H3ForwardStage1 H3ForwardRadix3.
import Ring.IntID IntOrder.

op it0 (a0 a1 : W16.t) = fqmul omega (a1 - a0).
op iu0 (a0 a1 a2 : W16.t) = barrett (a0 + a1 + a2).
op iu1 (z0 a0 a1 a2 : W16.t) = fqmul z0 (a2 - a0 + it0 a0 a1).
op iu2 (z1 a0 a1 a2 : W16.t) = fqmul z1 (a2 - a1 - it0 a0 a1).

lemma ir3_butterfly (z0 z1 a0 a1 a2 : W16.t) :
  -3457 < W16.to_sint z0 < 3457 => -3457 < W16.to_sint z1 < 3457 =>
  -3457 <= W16.to_sint a0 < 3457 => -3457 <= W16.to_sint a1 < 3457 => -3457 <= W16.to_sint a2 < 3457 =>
  -3457 <= W16.to_sint (iu0 a0 a1 a2) < 3457 /\
  -3457 <= W16.to_sint (iu1 z0 a0 a1 a2) < 3457 /\
  -3457 <= W16.to_sint (iu2 z1 a0 a1 a2) < 3457 /\
  tinv 3457 (decode omega) (decode z0) (decode z1) (W16.to_sint a0) (W16.to_sint a1) (W16.to_sint a2)
    (W16.to_sint (iu0 a0 a1 a2)) (W16.to_sint (iu1 z0 a0 a1 a2)) (W16.to_sint (iu2 z1 a0 a1 a2)).
proof.
move=> Hz0 Hz1 H0 H1 H2.
have Om : W16.to_sint omega = -886 by rewrite /omega W16.of_sintK /W16.smod.
have Ed : W16.to_sint (a1 - a0) = W16.to_sint a1 - W16.to_sint a0 by apply subE; smt().
have [Tb Tc] := fqmul_spec omega (a1 - a0) _; first by rewrite Om Ed; smt().
move: Tb Tc; rewrite -/(it0 a0 a1) => Tb Tc.
pose t0 := it0 a0 a1.
have E1 : W16.to_sint (a2 - a0 + t0) = W16.to_sint a2 - W16.to_sint a0 + W16.to_sint t0.
+ by rewrite addE ?subE //; smt().
have E2 : W16.to_sint (a2 - a1 - t0) = W16.to_sint a2 - W16.to_sint a1 - W16.to_sint t0.
+ by rewrite subE ?subE //; smt().
have E0 : W16.to_sint (a0 + a1 + a2) = W16.to_sint a0 + W16.to_sint a1 + W16.to_sint a2.
+ by rewrite addE ?addE //; smt().
have [U1b U1c] := fqmul_spec z0 (a2 - a0 + t0) _.
+ rewrite E1.
  have : `|W16.to_sint z0 * (W16.to_sint a2 - W16.to_sint a0 + W16.to_sint t0)| <= 3457 * 10371.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have [U2b U2c] := fqmul_spec z1 (a2 - a1 - t0) _.
+ rewrite E2.
  have : `|W16.to_sint z1 * (W16.to_sint a2 - W16.to_sint a1 - W16.to_sint t0)| <= 3457 * 10371.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have [B0 C0] := barrett_spec (a0 + a1 + a2) _; first by rewrite E0; smt().
rewrite /iu0 /iu1 /iu2 -/t0.
split; first smt().
split; first exact U1b.
split; first exact U2b.
have t0c : (W16.to_sint t0 - decode omega * (W16.to_sint a1 - W16.to_sint a0)) %% 3457 = 0.
+ by apply sub0; rewrite Tc Ed.
split; first by rewrite C0 E0.
split.
+ rewrite U1c E1; apply back.
  have -> : decode z0 * (W16.to_sint a2 - W16.to_sint a0 + W16.to_sint t0) -
            decode z0 * (W16.to_sint a2 - W16.to_sint a0 + decode omega * (W16.to_sint a1 - W16.to_sint a0)) =
            decode z0 * (W16.to_sint t0 - decode omega * (W16.to_sint a1 - W16.to_sint a0)) by ring.
  by apply mul0.
rewrite U2c E2; apply back.
have -> : decode z1 * (W16.to_sint a2 - W16.to_sint a1 - W16.to_sint t0) -
          decode z1 * (W16.to_sint a2 - W16.to_sint a1 - decode omega * (W16.to_sint a1 - W16.to_sint a0)) =
          (- decode z1) * (W16.to_sint t0 - decode omega * (W16.to_sint a1 - W16.to_sint a0)) by ring.
by apply mul0.
qed.

op ir3write (rp : BArray2304.t) (p s : int) (z0 z1 : W16.t) =
  let a0 = BArray2304.get16 rp p in
  let a1 = BArray2304.get16 rp (p + s) in
  let a2 = BArray2304.get16 rp (p + 2 * s) in
  BArray2304.set16 (BArray2304.set16 (BArray2304.set16 rp p (iu0 a0 a1 a2))
    (p + s) (iu1 z0 a0 a1 a2)) (p + 2 * s) (iu2 z1 a0 a1 a2).

op [opaque] ir3ok (z0 z1 : W16.t) (A rp : BArray2304.t) (p s : int) =
  -3457 <= observe rp p < 3457 /\ -3457 <= observe rp (p + s) < 3457 /\ -3457 <= observe rp (p + 2 * s) < 3457 /\
  tinv 3457 (decode omega) (decode z0) (decode z1) (observe A p) (observe A (p + s)) (observe A (p + 2 * s))
    (observe rp p) (observe rp (p + s)) (observe rp (p + 2 * s)).

lemma ir3_frame (z0 z1 : W16.t) (A rp rq : BArray2304.t) (p s : int) :
  observe rq p = observe rp p => observe rq (p + s) = observe rp (p + s) =>
  observe rq (p + 2 * s) = observe rp (p + 2 * s) => ir3ok z0 z1 A rp p s => ir3ok z0 z1 A rq p s.
proof. by rewrite /ir3ok => -> -> ->. qed.

lemma ir3write_other (rp : BArray2304.t) (p s : int) (z0 z1 : W16.t) (j : int) :
  0 < s => 0 <= p => p + 2 * s < 1152 => j <> p => j <> p + s => j <> p + 2 * s =>
  observe (ir3write rp p s z0 z1) j = observe rp j.
proof.
move=> Hs Hp Hq H0 H1 H2.
by rewrite /ir3write /observe /= !get_set16 1..3:/# ifF 1:/# ifF 1:/# ifF 1:/#.
qed.

lemma ir3write_ok (A rp : BArray2304.t) (p s : int) (z0 z1 : W16.t) :
  0 < s => 0 <= p => p + 2 * s < 1152 =>
  -3457 < W16.to_sint z0 < 3457 => -3457 < W16.to_sint z1 < 3457 =>
  observe rp p = observe A p => observe rp (p + s) = observe A (p + s) => observe rp (p + 2 * s) = observe A (p + 2 * s) =>
  -3457 <= observe A p < 3457 => -3457 <= observe A (p + s) < 3457 => -3457 <= observe A (p + 2 * s) < 3457 =>
  ir3ok z0 z1 A (ir3write rp p s z0 z1) p s.
proof.
move=> Hs Hp Hq Hz0 Hz1 E0 E1 E2 B0 B1 B2.
pose a0 := BArray2304.get16 rp p.
pose a1 := BArray2304.get16 rp (p + s).
pose a2 := BArray2304.get16 rp (p + 2 * s).
have G0 : BArray2304.get16 (ir3write rp p s z0 z1) p = iu0 a0 a1 a2.
+ by rewrite /ir3write /= get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/#.
have G1 : BArray2304.get16 (ir3write rp p s z0 z1) (p + s) = iu1 z0 a0 a1 a2.
+ by rewrite /ir3write /= get_set16 1:/# ifF 1:/# get_set16 1:/#.
have G2 : BArray2304.get16 (ir3write rp p s z0 z1) (p + 2 * s) = iu2 z1 a0 a1 a2.
+ by rewrite /ir3write /= get_set16 1:/#.
rewrite /ir3ok /observe G0 G1 G2.
move: E0 E1 E2 B0 B1 B2; rewrite /observe -/a0 -/a1 -/a2 => E0 E1 E2 B0 B1 B2.
rewrite -E0 -E1 -E2.
by apply ir3_butterfly; rewrite ?E0 ?E1 ?E2.
qed.

op ilay3 (A rp : BArray2304.t) (s kinv cnt : int) =
  forall b i, 0 <= b < cnt => 0 <= i < s =>
    ir3ok (ztab (kinv - 2 * b - 1)) (ztab (kinv - 2 * b)) A rp (3 * s * b + i) s.

lemma ir3_istep (A rp : BArray2304.t) (s B base kinv p : int) (z0 z1 : W16.t) :
  0 < s => 0 <= B => base = 3 * s * B => 0 <= base => base + 3 * s <= 1152 => base <= p < base + s => in_q A =>
  -3457 < W16.to_sint z0 < 3457 => -3457 < W16.to_sint z1 < 3457 =>
  (forall q, base <= q < p => ir3ok z0 z1 A rp q s) =>
  (forall j, base <= j < 1152 => !(base <= j < p) => !(base + s <= j < p + s) =>
     !(base + 2 * s <= j < p + 2 * s) => observe rp j = observe A j) =>
  ilay3 A rp s kinv B =>
  (forall q, base <= q < p + 1 => ir3ok z0 z1 A (ir3write rp p s z0 z1) q s) /\
  (forall j, base <= j < 1152 => !(base <= j < p + 1) => !(base + s <= j < p + 1 + s) =>
     !(base + 2 * s <= j < p + 1 + 2 * s) => observe (ir3write rp p s z0 z1) j = observe A j) /\
  ilay3 A (ir3write rp p s z0 z1) s kinv B.
proof.
move=> Hs HB Hb Hb0 Hbase Hp Hin Hz0 Hz1 Hpre Hun Hlay.
have O : forall j, 0 <= j < 1152 => j <> p => j <> p + s => j <> p + 2 * s =>
  observe (ir3write rp p s z0 z1) j = observe rp j.
+ move=> j Hj H0 H1 H2; apply ir3write_other => //.
  - by clear Hpre Hun Hlay Hin Hb; smt().
  by clear Hpre Hun Hlay Hin Hb; smt().
have LAY : ilay3 A (ir3write rp p s z0 z1) s kinv B.
+ move=> b i Hbb Hi.
  have L : 3 * s * b + 3 * s <= base.
  - rewrite Hb (_ : 3 * s * b + 3 * s = 3 * s * (b + 1)) 1:#ring.
    by apply ler_wpmul2l; smt().
  have Lb : 0 <= 3 * s * b by apply mulr_ge0; smt().
  apply (ir3_frame _ _ A rp); last by apply Hlay.
  * by rewrite O; clear Hpre Hun Hlay O Hin Hb; smt().
  * by rewrite O; clear Hpre Hun Hlay O Hin Hb; smt().
  by rewrite O; clear Hpre Hun Hlay O Hin Hb; smt().
clear Hb Hlay HB.
split.
+ move=> q Hq.
  case (q = p) => Eq.
  - rewrite Eq.
    have E0 : observe rp p = observe A p.
    + by apply Hun; clear Hpre Hun O Hin LAY; smt().
    have E1 : observe rp (p + s) = observe A (p + s).
    + by apply Hun; clear Hpre Hun O Hin LAY; smt().
    have E2 : observe rp (p + 2 * s) = observe A (p + 2 * s).
    + by apply Hun; clear Hpre Hun O Hin LAY; smt().
    have B0 := Hin p _; first by clear Hpre Hun O Hin LAY; smt().
    have B1 := Hin (p + s) _; first by clear Hpre Hun O Hin LAY; smt().
    have B2 := Hin (p + 2 * s) _; first by clear Hpre Hun O Hin LAY; smt().
    have H1 : 0 <= p by clear Hpre Hun O Hin LAY; smt().
    have H2 : p + 2 * s < 1152 by clear Hpre Hun O Hin LAY; smt().
    exact (ir3write_ok A rp p s z0 z1 Hs H1 H2 Hz0 Hz1 E0 E1 E2 B0 B1 B2).
  have Hq' : base <= q < p by clear Hpre Hun O Hin LAY; smt().
  apply (ir3_frame z0 z1 A rp); last by apply Hpre.
  * by rewrite O; clear Hpre Hun O Hin LAY; smt().
  * by rewrite O; clear Hpre Hun O Hin LAY; smt().
  by rewrite O; clear Hpre Hun O Hin LAY; smt().
split; last exact LAY.
move=> j Hj H0 H1 H2.
rewrite O; first 4 by clear Hpre Hun O Hin LAY; smt().
by apply Hun; clear Hpre Hun O Hin LAY; smt().
qed.

op zil0 (kinv base s : int) = ztab (kinv - 2 * (base %/ (3 * s)) - 1).
op zil1 (kinv base s : int) = ztab (kinv - 2 * (base %/ (3 * s))).

op [opaque] ir3inner (A rp : BArray2304.t) (s kinv base p : int) =
  ilay3 A rp s kinv (base %/ (3 * s)) /\
  (forall q, base <= q < p => ir3ok (zil0 kinv base s) (zil1 kinv base s) A rp q s) /\
  (forall j, base <= j < 1152 => !(base <= j < p) => !(base + s <= j < p + s) =>
     !(base + 2 * s <= j < p + 2 * s) => observe rp j = observe A j).

lemma ir3inner_step (A rp : BArray2304.t) (s kinv base p : int) :
  0 < s => 0 <= base => base %% (3 * s) = 0 => base + 3 * s <= 1152 => base <= p < base + s => in_q A =>
  kinv < 288 => 1 <= kinv - 2 * (base %/ (3 * s)) =>
  ir3inner A rp s kinv base p => ir3inner A (ir3write rp p s (zil0 kinv base s) (zil1 kinv base s)) s kinv base (p + 1).
proof.
move=> Hs Hb0 Hm Hb Hp Hin Hkinv Hk.
rewrite /ir3inner => [[Hlay [Hpre Hun]]].
have Hbd : base = 3 * s * (base %/ (3 * s)) by smt(divz_eq).
have [S1 [S2 S3]] := ir3_istep A rp s (base %/ (3 * s)) base kinv p (zil0 kinv base s) (zil1 kinv base s)
  Hs _ Hbd Hb0 Hb Hp Hin _ _ Hpre Hun Hlay.
+ smt(divz_ge0).
+ by apply ztab_range; smt(divz_ge0).
+ by apply ztab_range; smt(divz_ge0).
split; first exact S3.
split; first exact S1.
by move=> j H0 H1 H2 H3; apply S2; smt().
qed.



lemma ir3inner_open (A rp : BArray2304.t) (s kinv base : int) :
  ilay3 A rp s kinv (base %/ (3 * s)) => (forall j, base <= j < 1152 => observe rp j = observe A j) =>
  ir3inner A rp s kinv base base.
proof.
move=> Hlay Hun; rewrite /ir3inner.
split; first exact Hlay.
split; first smt().
by move=> j H0 H1 H2 H3; apply Hun; smt().
qed.

lemma ir3inner_close (A rp : BArray2304.t) (s kinv base : int) :
  0 < s => 0 <= base => base %% (3 * s) = 0 =>
  ir3inner A rp s kinv base (base + s) =>
  ilay3 A rp s kinv (base %/ (3 * s) + 1) /\ (forall j, base + 3 * s <= j < 1152 => observe rp j = observe A j).
proof.
move=> Hs Hb Hm; rewrite /ir3inner => [[Hlay [Hcur Hun]]].
have Hbd : base = 3 * s * (base %/ (3 * s)) by smt(divz_eq).
split.
+ move=> b i Hbb Hi.
  case (b < base %/ (3 * s)) => Hlt; first by apply Hlay; smt().
  have -> : b = base %/ (3 * s) by smt().
  rewrite -Hbd.
  have := Hcur (base + i) _; first smt().
  by rewrite /zil0 /zil1.
move=> j Hj; apply Hun; smt().
qed.
