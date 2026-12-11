(* M22 H3 (ported by port_h3.py from M21 H2) adapter: forward radix-2 layer of the H2 translation (generic step s),
   in the frozen Radix2ButterflyAlgebra.forward_pair form. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3ForwardView H3Arithmetic H3Common PolynomialBlock MixedInverse Radix2ButterflyAlgebra.
require import H3ForwardRadix3.
import Ring.IntID IntOrder.

op r2lo (z a0 a1 : W16.t) = barrett (a0 + fqmul z a1).
op r2hi (z a0 a1 : W16.t) = barrett (a0 - fqmul z a1).

lemma r2_butterfly (z a0 a1 : W16.t) :
  -3457 < W16.to_sint z < 3457 => -1728 <= W16.to_sint a0 <= 1728 => -1728 <= W16.to_sint a1 <= 1728 =>
  -1728 <= W16.to_sint (r2lo z a0 a1) <= 1728 /\ -1728 <= W16.to_sint (r2hi z a0 a1) <= 1728 /\
  forward_pair 3457 (decode z) (W16.to_sint a0) (W16.to_sint a1)
    (W16.to_sint (r2lo z a0 a1)) (W16.to_sint (r2hi z a0 a1)).
proof.
move=> Hz H0 H1.
have [TB TC] := fqmul_spec z a1 _.
+ have : `|W16.to_sint z * W16.to_sint a1| <= 3457 * 1728 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have E1 : W16.to_sint (a0 + fqmul z a1) = W16.to_sint a0 + W16.to_sint (fqmul z a1) by apply addE; smt().
have E2 : W16.to_sint (a0 - fqmul z a1) = W16.to_sint a0 - W16.to_sint (fqmul z a1) by apply subE; smt().
have [B1 C1] := barrett_spec (a0 + fqmul z a1) _; first by rewrite E1; smt().
have [B2 C2] := barrett_spec (a0 - fqmul z a1) _; first by rewrite E2; smt().
rewrite /r2lo /r2hi.
split; first exact B1.
split; first exact B2.
split.
+ by rewrite C1 E1; apply mod_add_eq.
by rewrite C2 E2; apply mod_sub_eq.
qed.

op r2write (rp : BArray2304.t) (p s : int) (z : W16.t) =
  let a0 = BArray2304.get16 rp p in
  let a1 = BArray2304.get16 rp (p + s) in
  BArray2304.set16 (BArray2304.set16 rp (p + s) (r2hi z a0 a1)) p (r2lo z a0 a1).

op [opaque] r2ok (z : W16.t) (A rp : BArray2304.t) (p s : int) =
  -1728 <= observe rp p <= 1728 /\ -1728 <= observe rp (p + s) <= 1728 /\
  forward_pair 3457 (decode z) (observe A p) (observe A (p + s)) (observe rp p) (observe rp (p + s)).

lemma r2_frame (z : W16.t) (A rp rq : BArray2304.t) (p s : int) :
  observe rq p = observe rp p => observe rq (p + s) = observe rp (p + s) => r2ok z A rp p s => r2ok z A rq p s.
proof. by rewrite /r2ok => -> ->. qed.

lemma r2write_other (rp : BArray2304.t) (p s : int) (z : W16.t) (j : int) :
  0 < s => 0 <= p => p + s < 1152 => j <> p => j <> p + s => observe (r2write rp p s z) j = observe rp j.
proof. by move=> Hs Hp Hq H0 H1; rewrite /r2write /observe /= !get_set16 1,2:/# ifF 1:/# ifF 1:/#. qed.

lemma r2write_ok (A rp : BArray2304.t) (p s : int) (z : W16.t) :
  0 < s => 0 <= p => p + s < 1152 => -3457 < W16.to_sint z < 3457 =>
  observe rp p = observe A p => observe rp (p + s) = observe A (p + s) =>
  -1728 <= observe A p <= 1728 => -1728 <= observe A (p + s) <= 1728 =>
  r2ok z A (r2write rp p s z) p s.
proof.
move=> Hs Hp Hq Hz E0 E1 B0 B1.
rewrite /r2ok /observe /r2write /=.
rewrite get_set16 1:/# /= get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
move: E0 E1 B0 B1; rewrite /observe => E0 E1 B0 B1.
rewrite -E0 -E1.
by apply r2_butterfly; rewrite ?E0 ?E1.
qed.

op lay2 (A rp : BArray2304.t) (s k0 cnt : int) =
  forall b i, 0 <= b < cnt => 0 <= i < s => r2ok (ztab (k0 + b)) A rp (2 * s * b + i) s.

op zl2 (k0 base s : int) = ztab (k0 + base %/ (2 * s)).

op [opaque] r2inner (A rp : BArray2304.t) (s k0 base p : int) =
  lay2 A rp s k0 (base %/ (2 * s)) /\
  (forall q, base <= q < p => r2ok (zl2 k0 base s) A rp q s) /\
  (forall j, base <= j < 1152 => !(base <= j < p) => !(base + s <= j < p + s) => observe rp j = observe A j).

lemma r2inner_step (A rp : BArray2304.t) (s k0 base p : int) :
  0 < s => 0 <= base => base %% (2 * s) = 0 => base + 2 * s <= 1152 => base <= p < base + s => bnd A =>
  0 <= k0 => k0 + base %/ (2 * s) < 288 =>
  r2inner A rp s k0 base p => r2inner A (r2write rp p s (zl2 k0 base s)) s k0 base (p + 1).
proof.
move=> Hs Hb0 Hm Hb Hp Hin Hk0 Hk.
rewrite /r2inner => [[Hlay [Hpre Hun]]].
have Hbd : base = 2 * s * (base %/ (2 * s)) by smt(divz_eq).
have Hz : -3457 < W16.to_sint (zl2 k0 base s) < 3457 by apply ztab_range; smt(divz_ge0).
have O : forall j, 0 <= j < 1152 => j <> p => j <> p + s => observe (r2write rp p s (zl2 k0 base s)) j = observe rp j.
+ move=> j Hj H0 H1; apply r2write_other => //.
  - by clear Hpre Hun Hlay Hin Hbd; smt().
  by clear Hpre Hun Hlay Hin Hbd; smt().
split.
+ move=> b i Hbb Hi.
  have L : 2 * s * b + 2 * s <= base.
  - rewrite {1}Hbd (_ : 2 * s * b + 2 * s = 2 * s * (b + 1)) 1:#ring.
    by apply ler_wpmul2l; smt().
  have Lb : 0 <= 2 * s * b by apply mulr_ge0; smt().
  apply (r2_frame _ A rp); last by apply Hlay.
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
    exact (r2write_ok A rp p s (zl2 k0 base s) Hs H1 H2 Hz E0 E1 B0 B1).
  have Hq' : base <= q < p by clear Hpre Hun O Hin; smt().
  apply (r2_frame _ A rp); last by apply Hpre.
  * by rewrite O; clear Hpre Hun O Hin; smt().
  by rewrite O; clear Hpre Hun O Hin; smt().
move=> j Hj H0 H1.
rewrite O; first 3 by clear Hpre Hun O Hin; smt().
by apply Hun; clear Hpre Hun O Hin; smt().
qed.

lemma r2inner_open (A rp : BArray2304.t) (s k0 base : int) :
  lay2 A rp s k0 (base %/ (2 * s)) => (forall j, base <= j < 1152 => observe rp j = observe A j) =>
  r2inner A rp s k0 base base.
proof.
move=> Hlay Hun; rewrite /r2inner.
split; first exact Hlay.
split; first smt().
by move=> j H0 H1 H2; apply Hun; smt().
qed.

lemma r2inner_close (A rp : BArray2304.t) (s k0 base : int) :
  0 < s => 0 <= base => base %% (2 * s) = 0 =>
  r2inner A rp s k0 base (base + s) =>
  lay2 A rp s k0 (base %/ (2 * s) + 1) /\ (forall j, base + 2 * s <= j < 1152 => observe rp j = observe A j).
proof.
move=> Hs Hb Hm; rewrite /r2inner => [[Hlay [Hcur Hun]]].
have Hbd : base = 2 * s * (base %/ (2 * s)) by smt(divz_eq).
split.
+ move=> b i Hbb Hi.
  case (b < base %/ (2 * s)) => Hlt; first by apply Hlay; smt().
  have -> : b = base %/ (2 * s) by smt().
  rewrite -Hbd.
  have := Hcur (base + i) _; first smt().
  by rewrite /zl2.
move=> j Hj; apply Hun; smt().
qed.
