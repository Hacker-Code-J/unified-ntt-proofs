(* M20 R2 adapter: ML-KEM ref _poly_basemul. For every leaf k the output pair is
   R^-1 * ((a0 + a1 X)(b0 + b1 X) mod X^2 - gamma_k), gamma_k = residue_point k. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray128 BArray256 BArray512 SBArray256_128 R2Target.
require MLKEMArithmetic.
require import PolynomialBlock MLKEMInverseArithmetic MLKEMInverseLayer MLKEMBasemulRoots.
require MLKEMResiduePoints.
import Ring.IntID IntOrder.

lemma red_corr (p : int) :
  -32768 * 3329 <= p < 32768 * 3329 =>
  -3329 <= red p < 3329 /\ red p %% 3329 = (p * 169) %% 3329.
proof.
move=> Hp.
have := MLKEMArithmetic.SignedReductions.SREDCp_corr p _ _.
+ by rewrite /MLKEMArithmetic.q /MLKEMArithmetic.SignedReductions.R.
+ by move: Hp; rewrite /MLKEMArithmetic.q /MLKEMArithmetic.SignedReductions.R.
by rewrite /red /MLKEMArithmetic.q.
qed.

op cb (x : int) = -3330 < x < 3330.

lemma pair_arith (a0 a1 b0 b1 z u v w x y : W16.t) :
  cb (W16.to_sint a0) => cb (W16.to_sint a1) => cb (W16.to_sint b0) => cb (W16.to_sint b1) =>
  -3329 <= W16.to_sint z < 3329 =>
  W16.to_sint u = red (W16.to_sint a1 * W16.to_sint b1) =>
  W16.to_sint v = red (W16.to_sint u * W16.to_sint z) =>
  W16.to_sint w = red (W16.to_sint a0 * W16.to_sint b0) =>
  W16.to_sint x = red (W16.to_sint a0 * W16.to_sint b1) =>
  W16.to_sint y = red (W16.to_sint a1 * W16.to_sint b0) =>
  -6658 <= W16.to_sint (v + w) < 6658 /\ -6658 <= W16.to_sint (x + y) < 6658 /\
  W16.to_sint (v + w) %% 3329 =
    (169 * (W16.to_sint a0 * W16.to_sint b0 + MLKEMInverseArithmetic.decode z * (W16.to_sint a1 * W16.to_sint b1))) %% 3329 /\
  W16.to_sint (x + y) %% 3329 =
    (169 * (W16.to_sint a0 * W16.to_sint b1 + W16.to_sint a1 * W16.to_sint b0)) %% 3329.
proof.
rewrite /cb => Ha0 Ha1 Hb0 Hb1 Hz Hu Hv Hw Hx Hy.
have P : forall s t, -3330 < s < 3330 => -3330 < t < 3330 => -32768 * 3329 <= s * t < 32768 * 3329.
+ move=> s t Hs Ht.
  have : `|s * t| <= 3329 * 3329 by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have [Ub Uc] := red_corr _ (P _ _ Ha1 Hb1).
have [Vb Vc] := red_corr (W16.to_sint u * W16.to_sint z) _; first by rewrite Hu; apply P; smt().
have [Wb Wc] := red_corr _ (P _ _ Ha0 Hb0).
have [Xb Xc] := red_corr _ (P _ _ Ha0 Hb1).
have [Yb Yc] := red_corr _ (P _ _ Ha1 Hb0).
have Evw : W16.to_sint (v + w) = W16.to_sint v + W16.to_sint w.
+ apply W16.to_sintD_small; smt().
have Exy : W16.to_sint (x + y) = W16.to_sint x + W16.to_sint y.
+ apply W16.to_sintD_small; smt().
rewrite Evw Exy.
split; first smt().
split; first smt().
have Q : forall (s t : int), s %% 3329 = t %% 3329 => (s * 1) %% 3329 = t %% 3329 by smt().
have Ev : W16.to_sint v %% 3329 =
    (169 * (MLKEMInverseArithmetic.decode z * (W16.to_sint a1 * W16.to_sint b1))) %% 3329.
+ rewrite Hv Vc.
  have E1 : (W16.to_sint u * W16.to_sint z * 169) %% 3329 =
            ((W16.to_sint a1 * W16.to_sint b1 * 169) * W16.to_sint z * 169) %% 3329.
  - apply (mod_mul_eq _ 169 _ 169); last done.
    by apply (mod_mul_eq _ (W16.to_sint z) _ (W16.to_sint z)); [rewrite Hu Uc | done].
  have E2 : (169 * (MLKEMInverseArithmetic.decode z * (W16.to_sint a1 * W16.to_sint b1))) %% 3329 =
            (169 * ((W16.to_sint z * 169) * (W16.to_sint a1 * W16.to_sint b1))) %% 3329.
  - apply (mod_mul_eq 169 _ 169); first done.
    apply (mod_mul_eq _ (W16.to_sint a1 * W16.to_sint b1) _ (W16.to_sint a1 * W16.to_sint b1)); last done.
    by rewrite /MLKEMInverseArithmetic.decode /MLKEMArithmetic.decode modz_mod.
  have E3 : 169 * (W16.to_sint z * 169 * (W16.to_sint a1 * W16.to_sint b1)) =
            W16.to_sint a1 * W16.to_sint b1 * 169 * W16.to_sint z * 169 by ring.
  by rewrite E1 E2 E3.
have Ew : W16.to_sint w %% 3329 = (169 * (W16.to_sint a0 * W16.to_sint b0)) %% 3329.
+ by rewrite Hw Wc (_ : W16.to_sint a0 * W16.to_sint b0 * 169 = 169 * (W16.to_sint a0 * W16.to_sint b0)) 1:#ring.
have Ex : W16.to_sint x %% 3329 = (169 * (W16.to_sint a0 * W16.to_sint b1)) %% 3329.
+ by rewrite Hx Xc (_ : W16.to_sint a0 * W16.to_sint b1 * 169 = 169 * (W16.to_sint a0 * W16.to_sint b1)) 1:#ring.
have Ey : W16.to_sint y %% 3329 = (169 * (W16.to_sint a1 * W16.to_sint b0)) %% 3329.
+ by rewrite Hy Yc (_ : W16.to_sint a1 * W16.to_sint b0 * 169 = 169 * (W16.to_sint a1 * W16.to_sint b0)) 1:#ring.
split.
+ rewrite (mod_add_eq _ _ _ _ 3329 Ev Ew).
  by rewrite (_ : 169 * (MLKEMInverseArithmetic.decode z * (W16.to_sint a1 * W16.to_sint b1)) +
     169 * (W16.to_sint a0 * W16.to_sint b0) = 169 * (W16.to_sint a0 * W16.to_sint b0 +
     MLKEMInverseArithmetic.decode z * (W16.to_sint a1 * W16.to_sint b1))) 1:#ring.
rewrite (mod_add_eq _ _ _ _ 3329 Ex Ey).
by rewrite (_ : 169 * (W16.to_sint a0 * W16.to_sint b1) + 169 * (W16.to_sint a1 * W16.to_sint b0) =
   169 * (W16.to_sint a0 * W16.to_sint b1 + W16.to_sint a1 * W16.to_sint b0)) 1:#ring.
qed.

lemma zeta_sub (m : int) : 0 <= m < 64 =>
  BArray128.get16 (SBArray256_128.get_sub16 R2Target.jzetas 64) m = BArray256.get16 R2Target.jzetas (64 + m).
proof.
move=> Hm.
rewrite SBArray256_128.get16d_get_sub 1:/#.
by congr; ring.
qed.

lemma shr2 (x : int) : x `|>>` 2 = x %/ 4.
proof. by rewrite /(`|>>`) /(`<<`) /=. qed.

op coef_bound (a : BArray512.t) = forall i, 0 <= i < 256 => cb (observe a i).

op pair_ok (A B out : BArray512.t) (k : int) =
  -6658 <= observe out (2 * k) < 6658 /\ -6658 <= observe out (2 * k + 1) < 6658 /\
  observe out (2 * k) %% 3329 =
    (169 * (observe A (2 * k) * observe B (2 * k) +
            MLKEMResiduePoints.residue_point k * (observe A (2 * k + 1) * observe B (2 * k + 1)))) %% 3329 /\
  observe out (2 * k + 1) %% 3329 =
    (169 * (observe A (2 * k) * observe B (2 * k + 1) + observe A (2 * k + 1) * observe B (2 * k))) %% 3329.

lemma pair_extend (A B rp : BArray512.t) (i : int) (z r0 r1 : W16.t) :
  0 <= i < 255 => i %% 2 = 0 =>
  (forall k, 0 <= k < i %/ 2 => pair_ok A B rp k) =>
  MLKEMInverseArithmetic.decode z = MLKEMResiduePoints.residue_point (i %/ 2) =>
  -6658 <= W16.to_sint r0 < 6658 => -6658 <= W16.to_sint r1 < 6658 =>
  W16.to_sint r0 %% 3329 =
    (169 * (observe A i * observe B i +
            MLKEMInverseArithmetic.decode z * (observe A (i + 1) * observe B (i + 1)))) %% 3329 =>
  W16.to_sint r1 %% 3329 =
    (169 * (observe A i * observe B (i + 1) + observe A (i + 1) * observe B i)) %% 3329 =>
  forall k, 0 <= k < i %/ 2 + 1 =>
    pair_ok A B (BArray512.set16 (BArray512.set16 rp i r0) (i + 1) r1) k.
proof.
move=> Hi Hev Hold Hz Hb0 Hb1 Hc0 Hc1 k Hk.
case (k < i %/ 2) => Hlt.
+ have := Hold k _; first smt().
  rewrite /pair_ok /observe.
  rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/#.
  by rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/#.
have Ek : 2 * k = i by smt().
rewrite /pair_ok Ek /observe.
rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
rewrite get_set16 1:/# /=.
rewrite (_ : k = i %/ 2) 1:/# -Hz.
by move: Hb0 Hb1 Hc0 Hc1; rewrite /observe.
qed.

lemma zeta_word (i : int) : 0 <= i < 256 =>
  BArray128.get16d (SBArray256_128.get_sub R2Target.jzetas 128) (2 * (i `|>>` 2)) =
  BArray256.get16 R2Target.jzetas (64 + i %/ 4).
proof.
move=> Hi; rewrite shr2.
rewrite SBArray256_128.get16d_get_sub 1:/#.
by congr; ring.
qed.

lemma to_sint_neg (w : W16.t) : -3329 <= W16.to_sint w < 3329 => W16.to_sint (- w) = - W16.to_sint w.
proof.
move=> H.
rewrite -{1}(MLKEMArithmetic.word16_signed w) -W16.of_intN W16.of_sintK /W16.smod /=.
case (0 <= W16.to_sint w) => Hs.
+ case (W16.to_sint w = 0) => H0; first by rewrite H0.
  rewrite (_ : (- W16.to_sint w) %% 65536 = 65536 - W16.to_sint w).
  - rewrite (_ : - W16.to_sint w = (-1) * 65536 + (65536 - W16.to_sint w)) 1:/# modzMDl modz_small; smt().
  smt().
rewrite modz_small; smt().
qed.

lemma basemul_hoare (A B : BArray512.t) : coef_bound A => coef_bound B =>
  hoare [R2Target.M._poly_basemul : ap = A /\ bp = B ==>
    forall k, 0 <= k < 128 => pair_ok A B res k].
proof.
move=> HA HB.
proc.
while (0 <= i <= 256 /\ i %% 4 = 0 /\ srp = rp /\ ap = A /\ bp = B /\
       forall k, 0 <= k < i %/ 2 => pair_ok A B rp k).
+ exists* i; elim* => i0.
  seq 22 : (i = i0 + 1 /\ 0 <= i0 < 253 /\ i0 %% 4 = 0 /\ srp = rp /\ ap = A /\ bp = B /\
            zeta_0 = BArray256.get16 R2Target.jzetas (64 + i0 %/ 4) /\
            forall k, 0 <= k < i0 %/ 2 + 1 => pair_ok A B rp k).
  - wp.
    ecall (fqmul_exact (W16.to_sint a1) (W16.to_sint b0)).
    ecall (fqmul_exact (W16.to_sint a0) (W16.to_sint b1)).
    wp.
    ecall (fqmul_exact (W16.to_sint a0) (W16.to_sint b0)).
    ecall (fqmul_exact (W16.to_sint r0) (W16.to_sint zeta_0)).
    ecall (fqmul_exact (W16.to_sint a1) (W16.to_sint b1)).
    wp; skip => /> &hr H0 H1 H2 Hpre Hlt u Hu v Hv w Hw x Hx y Hy.
    have Hm : 0 <= i0 %/ 4 < 64 by smt().
    have Ez := zeta_word i0 _; first smt().
    split; first exact Ez.
    move: Hv; rewrite Ez => Hv.
    have Zb := bm_range (i0 %/ 4) Hm.
    have Zc := bm_root (i0 %/ 4) Hm.
    have Hc := pair_arith (BArray512.get16 A i0) (BArray512.get16 A (i0 + 1))
      (BArray512.get16 B i0) (BArray512.get16 B (i0 + 1)) (BArray256.get16 R2Target.jzetas (64 + i0 %/ 4))
      u v w x y _ _ _ _ _ Hu Hv Hw Hx Hy.
    + by move: (HA i0 _); [smt() | rewrite /observe].
    + by move: (HA (i0 + 1) _); [smt() | rewrite /observe].
    + by move: (HB i0 _); [smt() | rewrite /observe].
    + by move: (HB (i0 + 1) _); [smt() | rewrite /observe].
    + smt().
    have [Hb0 [Hb1 [Hc0 Hc1]]] := Hc.
    have [Zr _] := Zc.
    have PE := pair_extend A B rp{hr} i0 (BArray256.get16 R2Target.jzetas (64 + i0 %/ 4)) (v + w) (x + y)
      _ _ Hpre _ Hb0 Hb1 _ _.
    + smt().
    + smt().
    + by rewrite /MLKEMInverseArithmetic.decode Zr; congr; smt().
    + by move: Hc0; rewrite /observe.
    + by move: Hc1; rewrite /observe.
    by move=> k Hk0 Hk1; move: (PE k _); [smt() | rewrite /pair_ok].
  wp.
  ecall (fqmul_exact (W16.to_sint a1) (W16.to_sint b0)).
  ecall (fqmul_exact (W16.to_sint a0) (W16.to_sint b1)).
  wp.
  ecall (fqmul_exact (W16.to_sint a0) (W16.to_sint b0)).
  ecall (fqmul_exact (W16.to_sint r0) (W16.to_sint zeta_0)).
  ecall (fqmul_exact (W16.to_sint a1) (W16.to_sint b1)).
  wp; skip => /> &hr H1 H2 H3 Hpre u Hu v Hv w Hw x Hx y Hy.
  have Hm : 0 <= i0 %/ 4 < 64 by smt().
  have Zb := bm_range (i0 %/ 4) Hm.
  have Zc := bm_root (i0 %/ 4) Hm.
  have [_ Zr] := Zc.
  have Nz := to_sint_neg (BArray256.get16 R2Target.jzetas (64 + i0 %/ 4)) _; first smt().
  have Nb : -3329 <= W16.to_sint (- BArray256.get16 R2Target.jzetas (64 + i0 %/ 4)) < 3329 by smt().
  have Hc := pair_arith (BArray512.get16 A (i0 + 2)) (BArray512.get16 A (i0 + 3))
    (BArray512.get16 B (i0 + 2)) (BArray512.get16 B (i0 + 3)) (- BArray256.get16 R2Target.jzetas (64 + i0 %/ 4))
    u v w x y _ _ _ _ Nb _ _ _ _ _.
  + by move: (HA (i0 + 2) _); [smt() | rewrite /observe].
  + by move: (HA (i0 + 3) _); [smt() | rewrite /observe].
  + by move: (HB (i0 + 2) _); [smt() | rewrite /observe].
  + by move: (HB (i0 + 3) _); [smt() | rewrite /observe].
  + by move: Hu; rewrite (_ : i0 + 1 + 1 + 1 - 1 + 1 = i0 + 3) 1:/#.
  + exact Hv.
  + by move: Hw; rewrite (_ : i0 + 1 + 1 = i0 + 2) 1:/#.
  + by move: Hx.
  + by move: Hy.
  have [Hb0 [Hb1 [Hc0 Hc1]]] := Hc.
  have PE := pair_extend A B rp{hr} (i0 + 2) (- BArray256.get16 R2Target.jzetas (64 + i0 %/ 4)) (v + w) (x + y)
    _ _ _ _ Hb0 Hb1 _ _.
  + smt().
  + smt().
  + by move=> k Hk; apply Hpre; smt().
  + by rewrite /MLKEMInverseArithmetic.decode Zr; congr; smt().
  + by move: Hc0; rewrite /observe.
  + by move: Hc1; rewrite /observe.
  split; first smt().
  split; first smt().
  by move=> k Hk0 Hk1; move: (PE k _); [smt() | rewrite /pair_ok].
auto => /> &hr.
split; first smt().
move=> i rp Hexit Hi0 Hi1 Hm Hdone k Hk0 Hk1.
by move: (Hdone k _); [smt() | rewrite /pair_ok].
qed.
