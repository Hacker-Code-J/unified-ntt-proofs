(* M20 R1: HAETAE NTT-domain product on the original exports.
   Caller shape used by HAETAE (matrix A already in the NTT domain, |A| < q):
     b' <- poly_ntt_jazz(b); r <- poly_basemul_jazz(r, ahat, b'); r <- poly_invntt_jazz(r)
   Result: every coefficient equals the exact integer negacyclic convolution
   of A's coefficient function with b, modulo q, centred in [-q,q).
   Reused unchanged: M08 forward theorem (HAETAEPolynomialCorrectness),
   frozen NegacyclicConvolution.conv_evaluation and PolynomialBlock. *)
require import AllCore IntDiv List Ring StdOrder StdBigop.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock NegacyclicConvolution.
require import HpolyProductTarget HAETAEInverseArithmetic HAETAEInverseLayer.
require import HAETAEInverseFull HAETAEInversePolynomial.
require HpolyTarget HAETAEStage128 HAETAELayer HAETAEEvaluationPoints HAETAEPolynomialCorrectness.
require HAETAEFullInstances0 HAETAEFullInstances7 HAETAEInverseInstances.
import Ring.IntID IntOrder Bigint.

(* ---------------- forward transform on the product model ---------------- *)
lemma ntt_equiv :
  equiv [HpolyProductTarget.M._poly_ntt ~ HpolyTarget.M._poly_ntt : ={rp} ==> ={res}].
proof. by proc; sim. qed.

lemma observe_same (a : BArray1024.t) (i : int) :
  HAETAEStage128.observe a i = observe a i.
proof. by rewrite /HAETAEStage128.observe /observe. qed.

op forward_post (bp out : BArray1024.t) =
  (forall k, 0 <= k < 256 => observe out k %% q =
     eval (observe bp) 0 256 (HAETAEEvaluationPoints.evaluation_point k) %% q) /\
  (forall k, 0 <= k < 256 => -2147483648 < observe out k < 2147483648).

lemma ntt_inner (bp : BArray1024.t) :
  HAETAEFullInstances0.Layer0.input_bound bp =>
  hoare [HpolyProductTarget.M._poly_ntt : rp = bp ==>
    HAETAEPolynomialCorrectness.polynomial_evaluation bp res /\
    HAETAEFullInstances7.Layer7.output_bound res].
proof.
move=> Hi.
conseq ntt_equiv (HAETAEPolynomialCorrectness.actual_ntt_polynomial_functional bp Hi) => //.
by move=> &1 ->; exists bp.
qed.

lemma forward_hoare (bp : BArray1024.t) :
  HAETAEFullInstances0.Layer0.input_bound bp =>
  hoare [HpolyProductTarget.M.poly_ntt_jazz : rp = bp ==> forward_post bp res].
proof.
move=> Hi.
proc.
call (ntt_inner bp Hi).
auto => /> _ r Heval Hbound.
have Eo : HAETAEStage128.observe = observe.
+ by apply fun_ext => a; apply fun_ext => i; rewrite observe_same.
move: Heval Hbound.
rewrite /HAETAEPolynomialCorrectness.polynomial_evaluation /HAETAEFullInstances7.Layer7.output_bound /HAETAEFullInstances7.Layer7.output_before /HAETAEFullInstances7.Layer7.bounded /HAETAELayer.observe Eo => Heval Hbound.
split.
+ by move=> k Hk0 Hk1; rewrite /q; exact (Heval k _).
move=> k Hk0 Hk1; have := Hbound k _; first smt().
simplify.
smt().
qed.

lemma forward_lossless : islossless HpolyProductTarget.M.poly_ntt_jazz.
proof.
proc.
call (_ : true ==> true).
+ conseq ntt_equiv HAETAEPolynomialCorrectness.actual_ntt_lossless => //.
  by move=> &1 _; exists rp{1}.
by auto.
qed.

(* ---------------- pointwise Montgomery product ---------------- *)
op basemul_pre (ap bp : BArray1024.t) =
  (forall k, 0 <= k < 256 => -q < observe ap k < q) /\
  (forall k, 0 <= k < 256 => -2147483648 < observe bp k < 2147483648).

op basemul_post (ap bp out : BArray1024.t) =
  forall k, 0 <= k < 256 => -q <= observe out k < q /\
    observe out k %% q = (observe ap k * observe bp k * 50386) %% q.

lemma basemul_hoare (A B : BArray1024.t) :
  basemul_pre A B =>
  hoare [HpolyProductTarget.M.poly_basemul_jazz : ap = A /\ bp = B ==> basemul_post A B res].
proof.
move=> [Ha Hb].
proc; inline HpolyProductTarget.M._poly_basemul.
wp.
while (0 <= i <= 256 /\ ap0 = A /\ bp0 = B /\
       forall k, 0 <= k < i => -q <= observe rp0 k < q /\
         observe rp0 k %% q = (observe A k * observe B k * 50386) %% q).
+ wp; ecall (fqmul_exact (W32.to_sint a) (W32.to_sint b)).
  auto => /> &hr Hi0 Hi1 Hdone Hloop r Hr.
  have Hi : 0 <= i{hr} < 256 by smt().
  have [Tb Tc] := pointwise_correct (observe A i{hr}) (observe B i{hr})
    (Ha i{hr} Hi) (Hb i{hr} Hi).
  split; first smt().
  move=> k Hk0 Hk1.
  rewrite /observe get_set32 1:/#.
  case (i{hr} = k) => E.
  - rewrite -E /= Hr.
    by move: Tb Tc; rewrite /observe.
  have := Hdone k _; first smt().
  by rewrite /observe.
auto => /> &hr.
split; first smt().
move=> i rp Hexit Hi0 Hi1 _ _ Hdone k Hk.
apply Hdone; smt().
qed.

lemma basemul_lossless : islossless HpolyProductTarget.M.poly_basemul_jazz.
proof.
proc; inline HpolyProductTarget.M._poly_basemul.
wp; while (0 <= i <= 256) (256 - i).
+ move=> z; wp; call fqmul_lossless; by auto => />; smt().
by auto => />; smt().
qed.

(* ---------------- composed product ---------------- *)
module HAETAEProduct = {
  proc mul(ahat:BArray1024.t, b:BArray1024.t, r:BArray1024.t) : BArray1024.t = {
    b <@ HpolyProductTarget.M.poly_ntt_jazz(b);
    r <@ HpolyProductTarget.M.poly_basemul_jazz(r, ahat, b);
    r <@ HpolyProductTarget.M.poly_invntt_jazz(r);
    return r;
  }
}.

op ntt_domain (ahat : BArray1024.t) (acoeff : int -> int) =
  forall k, 0 <= k < 256 => -q < observe ahat k < q /\
    observe ahat k %% q =
      eval acoeff 0 256 (HAETAEEvaluationPoints.evaluation_point k) %% q.

op product_post (acoeff : int -> int) (bp out : BArray1024.t) =
  forall i, 0 <= i < 256 => -q <= observe out i < q /\
    observe out i %% q = conv acoeff (observe bp) i %% q.

lemma eval_scale (s : int) (f : int -> int) (x : int) :
  eval (fun i => s * f i) 0 256 x = s * eval f 0 256 x.
proof.
rewrite /eval BIA.mulr_sumr; apply BIA.eq_big_int => i Hi /=; ring.
qed.

lemma inverse_hoare (cp : BArray1024.t) (coeff : int -> int) :
  input_bound cp => input_evaluations cp coeff =>
  hoare [HpolyProductTarget.M.poly_invntt_jazz : rp = cp ==> coefficient_result coeff res].
proof.
move=> Hi He.
conseq (_ : rp = cp ==> exists trace, full_relation cp trace res).
+ move=> &hr _ r [trace Ht]; exact (full_relation_polynomial cp r trace coeff Ht He).
proc.
call (actual_inverse_trace cp Hi).
by auto => />; rewrite /SLH64.protect_ptr.
qed.

lemma basemul_call (A B : BArray1024.t) :
  hoare [HpolyProductTarget.M.poly_basemul_jazz :
    ap = A /\ bp = B /\ basemul_pre A B ==> basemul_post A B res].
proof.
case (basemul_pre A B) => H; last by exfalso => /#.
by conseq (basemul_hoare A B H) => /#.
qed.

lemma inverse_call (cp : BArray1024.t) (coeff : int -> int) :
  hoare [HpolyProductTarget.M.poly_invntt_jazz :
    rp = cp /\ input_bound cp /\ input_evaluations cp coeff ==> coefficient_result coeff res].
proof.
case (input_bound cp /\ input_evaluations cp coeff) => [[Hi He]|H]; last by exfalso => /#.
by conseq (inverse_hoare cp coeff Hi He) => /#.
qed.

lemma mulmod3 (x y x' y' s m : int) :
  x %% m = x' %% m => y %% m = y' %% m => (x * y * s) %% m = (s * (x' * y')) %% m.
proof.
move=> Hx Hy.
have Hxy : (x * y) %% m = (x' * y') %% m.
+ by rewrite -modzMml Hx modzMml -modzMmr Hy modzMmr.
have -> : s * (x' * y') = x' * y' * s by ring.
by rewrite -modzMml Hxy modzMml.
qed.

op scaled_conv (acoeff : int -> int) (bp : BArray1024.t) : int -> int =
  fun i => 50386 * conv acoeff (observe bp) i.

lemma product_evaluations (A bh c B : BArray1024.t) (acoeff : int -> int) :
  ntt_domain A acoeff => forward_post B bh => basemul_post A bh c =>
  input_bound c /\ input_evaluations c (scaled_conv acoeff B).
proof.
move=> HA [HF _] HC.
split.
+ rewrite /input_bound /HAETAEInverseInstances.Layer0.input_bound => i Hi.
  have [Hb _] := HC i Hi; move: Hb; rewrite /q; smt().
move=> k Hk.
have [_ Ec] := HC k Hk.
have [_ Ea] := HA k Hk.
have Eb := HF k Hk.
have Hroot : HAETAEEvaluationPoints.evaluation_point k ^ 256 %% 64513 = (-1) %% 64513.
+ by rewrite (HAETAEEvaluationPoints.evaluation_point_is_root k Hk).
have Econv := conv_evaluation acoeff (observe B) (HAETAEEvaluationPoints.evaluation_point k) 64513 Hroot.
move: Ec Ea Eb; rewrite /q => Ec Ea Eb.
rewrite /scaled_conv eval_scale Ec.
rewrite (mulmod3 (observe A k) (observe bh k)
  (eval acoeff 0 256 (HAETAEEvaluationPoints.evaluation_point k))
  (eval (observe B) 0 256 (HAETAEEvaluationPoints.evaluation_point k)) 50386 64513 Ea Eb).
by rewrite -modzMmr -Econv modzMmr.
qed.

lemma product_hoare (A B : BArray1024.t) (acoeff : int -> int) :
  ntt_domain A acoeff => HAETAEFullInstances0.Layer0.input_bound B =>
  hoare [HAETAEProduct.mul : ahat = A /\ b = B ==> product_post acoeff B res].
proof.
move=> HA HB.
proc.
seq 1 : (ahat = A /\ forward_post B b).
+ by call (forward_hoare B HB); auto.
exists* b; elim* => bh.
seq 1 : (basemul_post A bh r /\ forward_post B bh).
+ call (basemul_call A bh).
  auto => />; move: HA; rewrite /ntt_domain; smt().
exists* r; elim* => c.
call (inverse_call c (scaled_conv acoeff B)).
auto => /> Hc Hf Hfb.
have [Hi He] := product_evaluations A bh c B acoeff HA _ Hc; first by split.
split; first by split.
move=> _ _ out Hbound Hcoef i Hi0.
split; first by move: (Hbound i Hi0); rewrite /q.
rewrite /q (Hcoef i Hi0) /scaled_conv /=.
have -> : 4294967296 * (50386 * conv acoeff (observe B) i) =
  conv acoeff (observe B) i + (3354459135 * conv acoeff (observe B) i) * 64513 by ring.
by rewrite modzMDr.
qed.

lemma product_lossless : islossless HAETAEProduct.mul.
proof.
proc.
call (_ : true ==> true).
+ proc; call actual_inverse_lossless; by auto.
call basemul_lossless.
call forward_lossless.
by auto.
qed.

lemma product_total (A B : BArray1024.t) (acoeff : int -> int) :
  ntt_domain A acoeff => HAETAEFullInstances0.Layer0.input_bound B =>
  phoare [HAETAEProduct.mul : ahat = A /\ b = B ==> product_post acoeff B res] = 1%r.
proof.
move=> HA HB.
by conseq product_lossless (product_hoare A B acoeff HA HB).
qed.
