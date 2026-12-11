(* M22 H3 (ported by port_h3.py from M21 H2) adapter: inverse radix-2 layer of the H2 translation (generic step s),
   in the frozen Radix2ButterflyAlgebra.inverse_pair form (half = 1, inverse root
   -decode zeta). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3Arithmetic H3Common PolynomialBlock MixedInverse Radix2ButterflyAlgebra.
require import H3ForwardStage1.
import Ring.IntID IntOrder.

lemma w64_dec (i : W64.t) : 1 <= W64.to_uint i => W64.to_uint (i - W64.one) = W64.to_uint i - 1.
proof.
move=> H; rewrite W64.to_uintB 2://.
by rewrite W64.uleE /=.
qed.

op ir2lo (a0 t : W16.t) = barrett (a0 + t).
op ir2hi (z a0 t : W16.t) = fqmul z (t - a0).

lemma ir2_butterfly (z a0 t : W16.t) :
  -3457 < W16.to_sint z < 3457 => -3457 <= W16.to_sint a0 < 3457 => -3457 <= W16.to_sint t < 3457 =>
  -3457 <= W16.to_sint (ir2lo a0 t) < 3457 /\ -3457 <= W16.to_sint (ir2hi z a0 t) < 3457 /\
  inverse_pair 3457 1 (- decode z) (W16.to_sint a0) (W16.to_sint t)
    (W16.to_sint (ir2lo a0 t)) (W16.to_sint (ir2hi z a0 t)).
proof.
move=> Hz H0 H1.
have E1 : W16.to_sint (a0 + t) = W16.to_sint a0 + W16.to_sint t by apply addE; smt().
have E2 : W16.to_sint (t - a0) = W16.to_sint t - W16.to_sint a0 by apply subE; smt().
have [TB TC] := fqmul_spec z (t - a0) _.
+ rewrite E2.
  have : `|W16.to_sint z * (W16.to_sint t - W16.to_sint a0)| <= 3457 * 6914.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have [B1 C1] := barrett_spec (a0 + t) _; first by rewrite E1; smt().
rewrite /ir2lo /ir2hi.
split; first smt().
split; first exact TB.
rewrite /inverse_pair /=.
split; first by rewrite C1 E1.
rewrite TC E2.
by rewrite (_ : decode z * (W16.to_sint t - W16.to_sint a0) = (- decode z) * (W16.to_sint a0 - W16.to_sint t)) 1:#ring.
qed.

op ir2write (rp : BArray2304.t) (p s : int) (z : W16.t) =
  let t = BArray2304.get16 rp (p + s) in
  let a0 = BArray2304.get16 rp p in
  BArray2304.set16 (BArray2304.set16 rp (p + s) (ir2hi z a0 t)) p (ir2lo a0 t).

op [opaque] ir2ok (z : W16.t) (A rp : BArray2304.t) (p s : int) =
  -3457 <= observe rp p < 3457 /\ -3457 <= observe rp (p + s) < 3457 /\
  inverse_pair 3457 1 (- decode z) (observe A p) (observe A (p + s)) (observe rp p) (observe rp (p + s)).

lemma ir2_frame (z : W16.t) (A rp rq : BArray2304.t) (p s : int) :
  observe rq p = observe rp p => observe rq (p + s) = observe rp (p + s) => ir2ok z A rp p s => ir2ok z A rq p s.
proof. by rewrite /ir2ok => -> ->. qed.

lemma ir2write_other (rp : BArray2304.t) (p s : int) (z : W16.t) (j : int) :
  0 < s => 0 <= p => p + s < 1152 => j <> p => j <> p + s => observe (ir2write rp p s z) j = observe rp j.
proof. by move=> Hs Hp Hq H0 H1; rewrite /ir2write /observe /= !get_set16 1,2:/# ifF 1:/# ifF 1:/#. qed.

lemma ir2write_ok (A rp : BArray2304.t) (p s : int) (z : W16.t) :
  0 < s => 0 <= p => p + s < 1152 => -3457 < W16.to_sint z < 3457 =>
  observe rp p = observe A p => observe rp (p + s) = observe A (p + s) =>
  -3457 <= observe A p < 3457 => -3457 <= observe A (p + s) < 3457 =>
  ir2ok z A (ir2write rp p s z) p s.
proof.
move=> Hs Hp Hq Hz E0 E1 B0 B1.
rewrite /ir2ok /observe /ir2write /=.
rewrite get_set16 1:/# /= get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
move: E0 E1 B0 B1; rewrite /observe => E0 E1 B0 B1.
rewrite -E0 -E1.
by apply ir2_butterfly; rewrite ?E0 ?E1.
qed.

op ilay2 (A rp : BArray2304.t) (s kinv cnt : int) =
  forall b i, 0 <= b < cnt => 0 <= i < s => ir2ok (ztab (kinv - b)) A rp (2 * s * b + i) s.

op zil2 (kinv base s : int) = ztab (kinv - base %/ (2 * s)).

op [opaque] ir2inner (A rp : BArray2304.t) (s kinv base p : int) =
  ilay2 A rp s kinv (base %/ (2 * s)) /\
  (forall q, base <= q < p => ir2ok (zil2 kinv base s) A rp q s) /\
  (forall j, base <= j < 1152 => !(base <= j < p) => !(base + s <= j < p + s) => observe rp j = observe A j).

lemma ir2inner_step (A rp : BArray2304.t) (s kinv base p : int) :
  0 < s => 0 <= base => base %% (2 * s) = 0 => base + 2 * s <= 1152 => base <= p < base + s => in_q A =>
  kinv < 288 => 0 <= kinv - base %/ (2 * s) =>
  ir2inner A rp s kinv base p => ir2inner A (ir2write rp p s (zil2 kinv base s)) s kinv base (p + 1).
proof.
move=> Hs Hb0 Hm Hb Hp Hin Hk0 Hk.
rewrite /ir2inner => [[Hlay [Hpre Hun]]].
have Hbd : base = 2 * s * (base %/ (2 * s)) by smt(divz_eq).
have Hz : -3457 < W16.to_sint (zil2 kinv base s) < 3457 by apply ztab_range; smt(divz_ge0).
have O : forall j, 0 <= j < 1152 => j <> p => j <> p + s => observe (ir2write rp p s (zil2 kinv base s)) j = observe rp j.
+ move=> j Hj H0 H1; apply ir2write_other => //.
  - by clear Hpre Hun Hlay Hin Hbd; smt().
  by clear Hpre Hun Hlay Hin Hbd; smt().
split.
+ move=> b i Hbb Hi.
  have L : 2 * s * b + 2 * s <= base.
  - rewrite {1}Hbd (_ : 2 * s * b + 2 * s = 2 * s * (b + 1)) 1:#ring.
    by apply ler_wpmul2l; smt().
  have Lb : 0 <= 2 * s * b by apply mulr_ge0; smt().
  apply (ir2_frame _ A rp); last by apply Hlay.
  * by rewrite O; clear Hpre Hun Hlay O Hin Hbd; smt().
  by rewrite O; clear Hpre Hun Hlay O Hin Hbd; smt().
clear Hbd Hlay.
split.
+ move=> q Hq.
  case (q = p) => Eq.
  - rewrite Eq.
    have E0 : observe rp p = observe A p by apply Hun; clear Hpre Hun O Hin; smt().
    have E1 : observe rp (p + s) = observe A (p + s) by apply Hun; clear Hpre Hun O Hin; smt().
    have B0 := Hin p _; first by clear Hpre Hun O Hin; smt().
    have B1 := Hin (p + s) _; first by clear Hpre Hun O Hin; smt().
    have H1 : 0 <= p by clear Hpre Hun O Hin; smt().
    have H2 : p + s < 1152 by clear Hpre Hun O Hin; smt().
    exact (ir2write_ok A rp p s (zil2 kinv base s) Hs H1 H2 Hz E0 E1 B0 B1).
  have Hq' : base <= q < p by clear Hpre Hun O Hin; smt().
  apply (ir2_frame _ A rp); last by apply Hpre.
  * by rewrite O; clear Hpre Hun O Hin; smt().
  by rewrite O; clear Hpre Hun O Hin; smt().
move=> j Hj H0 H1.
rewrite O; first 3 by clear Hpre Hun O Hin; smt().
by apply Hun; clear Hpre Hun O Hin; smt().
qed.

lemma ir2inner_open (A rp : BArray2304.t) (s kinv base : int) :
  ilay2 A rp s kinv (base %/ (2 * s)) => (forall j, base <= j < 1152 => observe rp j = observe A j) =>
  ir2inner A rp s kinv base base.
proof.
move=> Hlay Hun; rewrite /ir2inner.
split; first exact Hlay.
split; first smt().
by move=> j H0 H1 H2; apply Hun; smt().
qed.

lemma ir2inner_close (A rp : BArray2304.t) (s kinv base : int) :
  0 < s => 0 <= base => base %% (2 * s) = 0 =>
  ir2inner A rp s kinv base (base + s) =>
  ilay2 A rp s kinv (base %/ (2 * s) + 1) /\ (forall j, base + 2 * s <= j < 1152 => observe rp j = observe A j).
proof.
move=> Hs Hb Hm; rewrite /ir2inner => [[Hlay [Hcur Hun]]].
have Hbd : base = 2 * s * (base %/ (2 * s)) by smt(divz_eq).
split.
+ move=> b i Hbb Hi.
  case (b < base %/ (2 * s)) => Hlt; first by apply Hlay; smt().
  have -> : b = base %/ (2 * s) by smt().
  rewrite -Hbd.
  have := Hcur (base + i) _; first smt().
  by rewrite /zil2.
move=> j Hj; apply Hun; smt().
qed.
