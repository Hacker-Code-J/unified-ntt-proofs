(* M20 R2: ML-KEM ref NTT product over the exports r2_ntt (= original _poly_ntt),
   r2_basemul (= _poly_basemul) and r2_invntt (= _poly_invntt):
     a' <- ntt(a); b' <- ntt(b); r <- basemul(r, a', b'); r <- invntt(r)
   For a, b in [-4096,4096), every output coefficient lies in [-3329,3329) and
   is congruent mod 3329 to the exact integer negacyclic convolution of a, b.
   Reused unchanged: M10 forward theorem (MLKEMQuadraticCorrectness).
   Core extension used: NegacyclicParity.residue_product. *)
require import AllCore IntDiv List Ring StdOrder StdBigop.
from Jasmin require import JWord JModel_x86.
require import BArray512 PolynomialBlock NegacyclicConvolution NegacyclicParity.
require import R2Target MLKEMInverseArithmetic MLKEMInverseLayer MLKEMInverseFull.
require import MLKEMInversePolynomial MLKEMBasemul.
require MLKEMRefTarget MLKEMLayer MLKEMQuadraticCorrectness MLKEMFinalReduce MLKEMResiduePoints.
require MLKEMFullInstances0 QuadraticRemainder.
import Ring.IntID IntOrder Bigint.

(* ---------------- forward transform ---------------- *)
lemma ntt_equiv :
  equiv [R2Target.M.r2_ntt ~ MLKEMRefTarget.M.mlkem_ref_ntt : rp{1} = polynomial{2} ==> ={res}].
proof. by proc; inline *; sim. qed.

op forward_post (bp out : BArray512.t) =
  (forall k, 0 <= k < 128 =>
     observe out (2 * k) %% 3329 =
       eval (ev (observe bp)) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329 /\
     observe out (2 * k + 1) %% 3329 =
       eval (od (observe bp)) 0 128 (MLKEMResiduePoints.residue_point k) %% 3329) /\
  coef_bound out.

lemma forward_hoare (bp : BArray512.t) :
  MLKEMFullInstances0.Layer0.input_bound bp =>
  hoare [R2Target.M.r2_ntt : rp = bp ==> forward_post bp res].
proof.
move=> Hi.
conseq ntt_equiv (MLKEMQuadraticCorrectness.actual_ntt_quadratic_functional bp Hi) => //.
+ by move=> &1 ->; exists bp.
move=> &1 &2 -> [Hrem [_ Hbound]].
split.
+ move=> k Hk.
  have H0 := Hrem k 0 Hk _; first done.
  have H1 := Hrem k 1 Hk _; first done.
  move: H0 H1; rewrite /QuadraticRemainder.component_eval /MLKEMLayer.observe /= => H0 H1.
  by rewrite /observe /ev /od /=; split; [exact H0 | exact H1].
move=> i Hi0; have := Hbound i Hi0.
by rewrite /MLKEMFinalReduce.output_bound /cb /MLKEMLayer.observe /observe; smt().
qed.

lemma forward_lossless : islossless R2Target.M.r2_ntt.
proof.
conseq ntt_equiv MLKEMQuadraticCorrectness.actual_ntt_lossless => //.
by move=> &1 _; exists rp{1}.
qed.

(* ---------------- base multiplication export ---------------- *)
lemma basemul_lossless : islossless R2Target.M.r2_basemul.
proof.
proc; inline R2Target.M._poly_basemul.
wp; while (0 <= i <= 256 /\ i %% 4 = 0) (256 - i).
+ move=> z; wp.
  do 10! (call fqmul_lossless; wp).
  by auto => />; smt().
by auto => />; smt().
qed.

lemma basemul_call (A B : BArray512.t) :
  hoare [R2Target.M.r2_basemul : ap = A /\ bp = B /\ coef_bound A /\ coef_bound B ==>
    forall k, 0 <= k < 128 => pair_ok A B res k].
proof.
case (coef_bound A /\ coef_bound B) => [[HA HB]|H]; last by exfalso => /#.
proc.
call (basemul_hoare A B HA HB).
by auto.
qed.

lemma inverse_call (cp : BArray512.t) (coeff : int -> int) :
  hoare [R2Target.M.r2_invntt : rp = cp /\ input_bound cp /\ input_residues cp coeff ==>
    coefficient_result coeff res].
proof.
case (input_bound cp /\ input_residues cp coeff) => [[Hi He]|H]; last by exfalso => /#.
conseq (_ : rp = cp ==> exists trace, full_relation cp trace res).
+ by move=> &hr _ r [trace Ht]; exact (full_relation_polynomial cp r trace coeff Ht He).
proc.
call (actual_inverse_trace cp Hi).
by auto.
qed.

lemma inverse_lossless : islossless R2Target.M.r2_invntt.
proof. by proc; call actual_inverse_lossless. qed.

(* ---------------- composed product ---------------- *)
module MLKEMProduct = {
  proc mul(a:BArray512.t, b:BArray512.t, r:BArray512.t) : BArray512.t = {
    a <@ R2Target.M.r2_ntt(a);
    b <@ R2Target.M.r2_ntt(b);
    r <@ R2Target.M.r2_basemul(r, a, b);
    r <@ R2Target.M.r2_invntt(r);
    return r;
  }
}.

op scaled_conv (A B : BArray512.t) : int -> int = fun i => 169 * conv (observe A) (observe B) i.

op product_post (A B out : BArray512.t) =
  forall i, 0 <= i < 256 => -3329 <= observe out i < 3329 /\
    observe out i %% 3329 = conv (observe A) (observe B) i %% 3329.

lemma eval_scale (s : int) (f : int -> int) (x : int) :
  eval (fun i => s * f i) 0 128 x = s * eval f 0 128 x.
proof. by rewrite /eval BIA.mulr_sumr; apply BIA.eq_big_int => i Hi /=; ring. qed.

lemma product_residues (A B fa fb c : BArray512.t) :
  forward_post A fa => forward_post B fb =>
  (forall k, 0 <= k < 128 => pair_ok fa fb c k) =>
  input_bound c /\ input_residues c (scaled_conv A B).
proof.
move=> [FA BA] [FB BB] HC.
split.
+ move=> i Hi.
  have Hk : 0 <= i %/ 2 < 128 by smt().
  have [B0 [B1 _]] := HC (i %/ 2) Hk.
  case (i %% 2 = 0) => Hp.
  - by rewrite (_ : i = 2 * (i %/ 2)) 1:/# /bounded.
  by rewrite (_ : i = 2 * (i %/ 2) + 1) 1:/# /bounded.
move=> k Hk.
have [_ [_ [C0 C1]]] := HC k Hk.
have [A0 A1] := FA k Hk.
have [E0 E1] := FB k Hk.
have Hroot : MLKEMResiduePoints.residue_point k ^ 128 %% 3329 = (-1) %% 3329.
+ by rewrite (MLKEMResiduePoints.residue_point_is_root k Hk).
have [R0 R1] := residue_product (observe A) (observe B) (MLKEMResiduePoints.residue_point k) 3329 Hroot.
rewrite /scaled_conv.
split.
+ have Eev : ev (fun i => 169 * conv (observe A) (observe B) i) =
             (fun i => 169 * ev (conv (observe A) (observe B)) i) by rewrite /ev.
  rewrite C0 Eev eval_scale.
  apply (mod_mul_eq 169 _ 169 _ 3329); first done.
  rewrite R0.
  apply mod_add_eq; first by apply mod_mul_eq.
  apply mod_mul_eq; first done.
  by apply mod_mul_eq.
have Eod : od (fun i => 169 * conv (observe A) (observe B) i) =
           (fun i => 169 * od (conv (observe A) (observe B)) i) by rewrite /od.
rewrite C1 Eod eval_scale.
apply (mod_mul_eq 169 _ 169 _ 3329); first done.
rewrite R1.
by apply mod_add_eq; apply mod_mul_eq.
qed.

lemma product_hoare (A B : BArray512.t) :
  MLKEMFullInstances0.Layer0.input_bound A => MLKEMFullInstances0.Layer0.input_bound B =>
  hoare [MLKEMProduct.mul : a = A /\ b = B ==> product_post A B res].
proof.
move=> HA HB.
proc.
seq 1 : (b = B /\ forward_post A a).
+ by call (forward_hoare A HA); auto.
seq 1 : (forward_post A a /\ forward_post B b).
+ by call (forward_hoare B HB); auto.
exists* a, b; elim* => fa fb.
seq 1 : (forward_post A fa /\ forward_post B fb /\ forall k, 0 <= k < 128 => pair_ok fa fb r k).
+ call (basemul_call fa fb).
  by auto => /> [_ ?] _ [_ ?].
exists* r; elim* => c.
call (inverse_call c (scaled_conv A B)).
auto => /> FA1 FA2 FB1 FB2 HC.
have [Hi He] := product_residues A B fa fb c _ _ HC; first 2 by split.
split; first by split.
move=> _ _ out Hbound Hcoef i Hii.
split; first exact (Hbound i Hii).
rewrite (Hcoef i Hii) /scaled_conv.
have -> : 65536 * (169 * conv (observe A) (observe B) i) =
  conv (observe A) (observe B) i + (3327 * conv (observe A) (observe B) i) * 3329 by ring.
by rewrite modzMDr.
qed.

lemma product_lossless : islossless MLKEMProduct.mul.
proof.
proc.
call inverse_lossless; call basemul_lossless; call forward_lossless; call forward_lossless.
by auto.
qed.

lemma product_total (A B : BArray512.t) :
  MLKEMFullInstances0.Layer0.input_bound A => MLKEMFullInstances0.Layer0.input_bound B =>
  phoare [MLKEMProduct.mul : a = A /\ b = B ==> product_post A B res] = 1%r.
proof.
move=> HA HB.
by conseq product_lossless (product_hoare A B HA HB) => /#.
qed.
