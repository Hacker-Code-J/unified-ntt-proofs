(* M22 H3 (ported by port_h3.py from M21 H2) adapter: forward radix-3 layer of the H2 translation (generic step s),
   in the MixedInverse.tfwd form. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3ForwardView H3Arithmetic H3Common PolynomialBlock MixedInverse.
import Ring.IntID IntOrder.

op omega : W16.t = W16.of_int 64650.

op r3t2 (z0 z1 a1 a2 : W16.t) = fqmul omega (fqmul z0 a1 - fqmul z1 a2).
op r3u0 (z0 z1 a0 a1 a2 : W16.t) = barrett (a0 + fqmul z0 a1 + fqmul z1 a2).
op r3u1 (z0 z1 a0 a1 a2 : W16.t) = barrett (a0 - fqmul z1 a2 + r3t2 z0 z1 a1 a2).
op r3u2 (z0 z1 a0 a1 a2 : W16.t) = barrett (a0 - fqmul z0 a1 - r3t2 z0 z1 a1 a2).

lemma r3_butterfly (z0 z1 a0 a1 a2 : W16.t) :
  -3457 < W16.to_sint z0 < 3457 => -3457 < W16.to_sint z1 < 3457 =>
  -1728 <= W16.to_sint a0 <= 1728 => -1728 <= W16.to_sint a1 <= 1728 => -1728 <= W16.to_sint a2 <= 1728 =>
  -1728 <= W16.to_sint (r3u0 z0 z1 a0 a1 a2) <= 1728 /\
  -1728 <= W16.to_sint (r3u1 z0 z1 a0 a1 a2) <= 1728 /\
  -1728 <= W16.to_sint (r3u2 z0 z1 a0 a1 a2) <= 1728 /\
  tfwd 3457 (decode z0) (decode z1) (decode omega) (W16.to_sint a0) (W16.to_sint a1) (W16.to_sint a2)
    (W16.to_sint (r3u0 z0 z1 a0 a1 a2)) (W16.to_sint (r3u1 z0 z1 a0 a1 a2)) (W16.to_sint (r3u2 z0 z1 a0 a1 a2)).
proof.
move=> Hz0 Hz1 H0 H1 H2.
have [T0b T0c] := fqmul_spec z0 a1 _.
+ have : `|W16.to_sint z0 * W16.to_sint a1| <= 3457 * 1728 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have [T1b T1c] := fqmul_spec z1 a2 _.
+ have : `|W16.to_sint z1 * W16.to_sint a2| <= 3457 * 1728 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have Om : W16.to_sint omega = -886 by rewrite /omega W16.of_sintK /W16.smod.
have Ed : W16.to_sint (fqmul z0 a1 - fqmul z1 a2) = W16.to_sint (fqmul z0 a1) - W16.to_sint (fqmul z1 a2).
+ by apply subE; smt().
have [T2b T2c] := fqmul_spec omega (fqmul z0 a1 - fqmul z1 a2) _; first by rewrite Om Ed; smt().
move: T2b T2c; rewrite -/(r3t2 z0 z1 a1 a2) => T2b T2c.
pose t0 := fqmul z0 a1; pose t1 := fqmul z1 a2; pose t2 := r3t2 z0 z1 a1 a2.
have E0 : W16.to_sint (a0 + t0 + t1) = W16.to_sint a0 + W16.to_sint t0 + W16.to_sint t1.
+ by rewrite addE ?addE //; smt().
have E1 : W16.to_sint (a0 - t1 + t2) = W16.to_sint a0 - W16.to_sint t1 + W16.to_sint t2.
+ by rewrite addE ?subE //; smt().
have E2 : W16.to_sint (a0 - t0 - t2) = W16.to_sint a0 - W16.to_sint t0 - W16.to_sint t2.
+ by rewrite subE ?subE //; smt().
have [B0 C0] := barrett_spec (a0 + t0 + t1) _; first by rewrite E0; smt().
have [B1 C1] := barrett_spec (a0 - t1 + t2) _; first by rewrite E1; smt().
have [B2 C2] := barrett_spec (a0 - t0 - t2) _; first by rewrite E2; smt().
rewrite /r3u0 /r3u1 /r3u2 -/t0 -/t1 -/t2.
split; first exact B0.
split; first exact B1.
split; first exact B2.
have t0c : (W16.to_sint t0 - decode z0 * W16.to_sint a1) %% 3457 = 0 by apply sub0.
have t1c : (W16.to_sint t1 - decode z1 * W16.to_sint a2) %% 3457 = 0 by apply sub0.
have t2c : (W16.to_sint t2 - decode omega * (W16.to_sint t0 - W16.to_sint t1)) %% 3457 = 0.
+ by apply sub0; rewrite /t2 T2c Ed.
split.
+ rewrite C0 E0; apply back.
  have -> : W16.to_sint a0 + W16.to_sint t0 + W16.to_sint t1 -
            (W16.to_sint a0 + decode z0 * W16.to_sint a1 + decode z1 * W16.to_sint a2) =
            (W16.to_sint t0 - decode z0 * W16.to_sint a1) + (W16.to_sint t1 - decode z1 * W16.to_sint a2) by ring.
  by apply add0.
split.
+ rewrite C1 E1; apply back.
  have -> : W16.to_sint a0 - W16.to_sint t1 + W16.to_sint t2 -
            (W16.to_sint a0 - decode z1 * W16.to_sint a2 +
             decode omega * (decode z0 * W16.to_sint a1 - decode z1 * W16.to_sint a2)) =
            (- (W16.to_sint t1 - decode z1 * W16.to_sint a2)) +
            (W16.to_sint t2 - decode omega * (W16.to_sint t0 - W16.to_sint t1)) +
            decode omega * ((W16.to_sint t0 - decode z0 * W16.to_sint a1) - (W16.to_sint t1 - decode z1 * W16.to_sint a2)) by ring.
  apply add0; first apply add0; first by apply neg0.
  - done.
  by apply mul0; apply add0; [done | apply neg0].
rewrite C2 E2; apply back.
have -> : W16.to_sint a0 - W16.to_sint t0 - W16.to_sint t2 -
          (W16.to_sint a0 - decode z0 * W16.to_sint a1 -
           decode omega * (decode z0 * W16.to_sint a1 - decode z1 * W16.to_sint a2)) =
          (- (W16.to_sint t0 - decode z0 * W16.to_sint a1)) +
          (- (W16.to_sint t2 - decode omega * (W16.to_sint t0 - W16.to_sint t1))) +
          (- decode omega) * ((W16.to_sint t0 - decode z0 * W16.to_sint a1) - (W16.to_sint t1 - decode z1 * W16.to_sint a2)) by ring.
apply add0; first apply add0; first by apply neg0.
- by apply neg0.
by apply mul0; apply add0; [done | apply neg0].
qed.

op r3write (rp : BArray2304.t) (p s : int) (z0 z1 : W16.t) =
  let a0 = BArray2304.get16 rp p in
  let a1 = BArray2304.get16 rp (p + s) in
  let a2 = BArray2304.get16 rp (p + 2 * s) in
  BArray2304.set16 (BArray2304.set16 (BArray2304.set16 rp (p + 2 * s) (r3u2 z0 z1 a0 a1 a2))
    (p + s) (r3u1 z0 z1 a0 a1 a2)) p (r3u0 z0 z1 a0 a1 a2).

op [opaque] r3ok (z0 z1 : W16.t) (A rp : BArray2304.t) (p s : int) =
  -1728 <= observe rp p <= 1728 /\ -1728 <= observe rp (p + s) <= 1728 /\ -1728 <= observe rp (p + 2 * s) <= 1728 /\
  tfwd 3457 (decode z0) (decode z1) (decode omega) (observe A p) (observe A (p + s)) (observe A (p + 2 * s))
    (observe rp p) (observe rp (p + s)) (observe rp (p + 2 * s)).

lemma r3_frame (z0 z1 : W16.t) (A rp rq : BArray2304.t) (p s : int) :
  observe rq p = observe rp p => observe rq (p + s) = observe rp (p + s) =>
  observe rq (p + 2 * s) = observe rp (p + 2 * s) => r3ok z0 z1 A rp p s => r3ok z0 z1 A rq p s.
proof. by rewrite /r3ok => -> -> ->. qed.

lemma r3write_other (rp : BArray2304.t) (p s : int) (z0 z1 : W16.t) (j : int) :
  0 < s => 0 <= p => p + 2 * s < 1152 => j <> p => j <> p + s => j <> p + 2 * s =>
  observe (r3write rp p s z0 z1) j = observe rp j.
proof.
move=> Hs Hp Hq H0 H1 H2.
by rewrite /r3write /observe /= !get_set16 1..3:/# ifF 1:/# ifF 1:/# ifF 1:/#.
qed.

lemma r3write_ok (A rp : BArray2304.t) (p s : int) (z0 z1 : W16.t) :
  0 < s => 0 <= p => p + 2 * s < 1152 =>
  -3457 < W16.to_sint z0 < 3457 => -3457 < W16.to_sint z1 < 3457 =>
  observe rp p = observe A p => observe rp (p + s) = observe A (p + s) => observe rp (p + 2 * s) = observe A (p + 2 * s) =>
  -1728 <= observe A p <= 1728 => -1728 <= observe A (p + s) <= 1728 => -1728 <= observe A (p + 2 * s) <= 1728 =>
  r3ok z0 z1 A (r3write rp p s z0 z1) p s.
proof.
move=> Hs Hp Hq Hz0 Hz1 E0 E1 E2 B0 B1 B2.
rewrite /r3ok /observe /r3write /=.
rewrite get_set16 1:/# /= get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
move: E0 E1 E2 B0 B1 B2; rewrite /observe => E0 E1 E2 B0 B1 B2.
rewrite -E0 -E1 -E2.
by apply r3_butterfly; rewrite ?E0 ?E1 ?E2.
qed.

op bnd (a : BArray2304.t) = forall j, 0 <= j < 1152 => -1728 <= observe a j <= 1728.

op lay3 (A rp : BArray2304.t) (s k0 cnt : int) =
  forall b i, 0 <= b < cnt => 0 <= i < s =>
    r3ok (ztab (k0 + 2 * b)) (ztab (k0 + 2 * b + 1)) A rp (3 * s * b + i) s.

lemma r3_istep (A rp : BArray2304.t) (s B base k0 p : int) (z0 z1 : W16.t) :
  0 < s => 0 <= B => base = 3 * s * B => 0 <= base => base + 3 * s <= 1152 => base <= p < base + s => bnd A =>
  -3457 < W16.to_sint z0 < 3457 => -3457 < W16.to_sint z1 < 3457 =>
  (forall q, base <= q < p => r3ok z0 z1 A rp q s) =>
  (forall j, base <= j < 1152 => !(base <= j < p) => !(base + s <= j < p + s) =>
     !(base + 2 * s <= j < p + 2 * s) => observe rp j = observe A j) =>
  lay3 A rp s k0 B =>
  (forall q, base <= q < p + 1 => r3ok z0 z1 A (r3write rp p s z0 z1) q s) /\
  (forall j, base <= j < 1152 => !(base <= j < p + 1) => !(base + s <= j < p + 1 + s) =>
     !(base + 2 * s <= j < p + 1 + 2 * s) => observe (r3write rp p s z0 z1) j = observe A j) /\
  lay3 A (r3write rp p s z0 z1) s k0 B.
proof.
move=> Hs HB Hb Hb0 Hbase Hp Hin Hz0 Hz1 Hpre Hun Hlay.
have O : forall j, 0 <= j < 1152 => j <> p => j <> p + s => j <> p + 2 * s =>
  observe (r3write rp p s z0 z1) j = observe rp j.
+ move=> j Hj H0 H1 H2; apply r3write_other => //.
  - by clear Hpre Hun Hlay Hin Hb; smt().
  by clear Hpre Hun Hlay Hin Hb; smt().
have LAY : lay3 A (r3write rp p s z0 z1) s k0 B.
+ move=> b i Hbb Hi.
  have L : 3 * s * b + 3 * s <= base.
  - rewrite Hb (_ : 3 * s * b + 3 * s = 3 * s * (b + 1)) 1:#ring.
    by apply ler_wpmul2l; smt().
  have Lb : 0 <= 3 * s * b by apply mulr_ge0; smt().
  apply (r3_frame _ _ A rp); last by apply Hlay.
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
    exact (r3write_ok A rp p s z0 z1 Hs H1 H2 Hz0 Hz1 E0 E1 E2 B0 B1 B2).
  have Hq' : base <= q < p by clear Hpre Hun O Hin LAY; smt().
  apply (r3_frame z0 z1 A rp); last by apply Hpre.
  * by rewrite O; clear Hpre Hun O Hin LAY; smt().
  * by rewrite O; clear Hpre Hun O Hin LAY; smt().
  by rewrite O; clear Hpre Hun O Hin LAY; smt().
split; last exact LAY.
move=> j Hj H0 H1 H2.
rewrite O; first 4 by clear Hpre Hun O Hin LAY; smt().
by apply Hun; clear Hpre Hun O Hin LAY; smt().
qed.

op zl0 (k0 base s : int) = ztab (k0 + 2 * (base %/ (3 * s))).
op zl1 (k0 base s : int) = ztab (k0 + 2 * (base %/ (3 * s)) + 1).

op [opaque] r3inner (A rp : BArray2304.t) (s k0 base p : int) =
  lay3 A rp s k0 (base %/ (3 * s)) /\
  (forall q, base <= q < p => r3ok (zl0 k0 base s) (zl1 k0 base s) A rp q s) /\
  (forall j, base <= j < 1152 => !(base <= j < p) => !(base + s <= j < p + s) =>
     !(base + 2 * s <= j < p + 2 * s) => observe rp j = observe A j).

lemma r3inner_step (A rp : BArray2304.t) (s k0 base p : int) :
  0 < s => 0 <= base => base %% (3 * s) = 0 => base + 3 * s <= 1152 => base <= p < base + s => bnd A =>
  0 <= k0 => k0 + 2 * (base %/ (3 * s)) + 1 < 288 =>
  r3inner A rp s k0 base p => r3inner A (r3write rp p s (zl0 k0 base s) (zl1 k0 base s)) s k0 base (p + 1).
proof.
move=> Hs Hb0 Hm Hb Hp Hin Hk0 Hk.
rewrite /r3inner => [[Hlay [Hpre Hun]]].
have Hbd : base = 3 * s * (base %/ (3 * s)) by smt(divz_eq).
have [S1 [S2 S3]] := r3_istep A rp s (base %/ (3 * s)) base k0 p (zl0 k0 base s) (zl1 k0 base s)
  Hs _ Hbd Hb0 Hb Hp Hin _ _ Hpre Hun Hlay.
+ smt(divz_ge0).
+ by apply ztab_range; smt(divz_ge0).
+ by apply ztab_range; smt(divz_ge0).
split; first exact S3.
split; first exact S1.
by move=> j H0 H1 H2 H3; apply S2; smt().
qed.



lemma r3inner_open (A rp : BArray2304.t) (s k0 base : int) :
  lay3 A rp s k0 (base %/ (3 * s)) => (forall j, base <= j < 1152 => observe rp j = observe A j) =>
  r3inner A rp s k0 base base.
proof.
move=> Hlay Hun; rewrite /r3inner.
split; first exact Hlay.
split; first smt().
by move=> j H0 H1 H2 H3; apply Hun; smt().
qed.

lemma r3inner_close (A rp : BArray2304.t) (s k0 base : int) :
  0 < s => 0 <= base => base %% (3 * s) = 0 =>
  r3inner A rp s k0 base (base + s) =>
  lay3 A rp s k0 (base %/ (3 * s) + 1) /\ (forall j, base + 3 * s <= j < 1152 => observe rp j = observe A j).
proof.
move=> Hs Hb Hm; rewrite /r3inner => [[Hlay [Hcur Hun]]].
have Hbd : base = 3 * s * (base %/ (3 * s)) by smt(divz_eq).
split.
+ move=> b i Hbb Hi.
  case (b < base %/ (3 * s)) => Hlt; first by apply Hlay; smt().
  have -> : b = base %/ (3 * s) by smt().
  rewrite -Hbd.
  have := Hcur (base + i) _; first smt().
  by rewrite /zl0 /zl1.
move=> j Hj; apply Hun; smt().
qed.
