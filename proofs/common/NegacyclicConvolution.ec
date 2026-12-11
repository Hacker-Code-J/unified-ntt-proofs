require import AllCore IntDiv Ring StdOrder StdBigop.
require import PolynomialBlock.
import IntID IntOrder Bigint.

(* The coefficient of X^k in X^i*b modulo X^n+1. *)
op shifted (n : int) (b : int -> int) (i k : int) =
  if i <= k then b (k-i) else -b (n+k-i).

(* Conventional integer negacyclic convolution.  No modular reduction occurs
   in this definition; centered CRT recovery targets these exact integers. *)
op conv (a b : int -> int) (k : int) =
  BIA.bigi predT (fun i => a i * shifted 256 b i k) 0 256.

lemma conv_coefficient a b k :
  conv a b k = BIA.bigi predT
    (fun i => a i * (if i <= k then b (k-i) else -b (256+k-i))) 0 256.
proof. by rewrite /conv /shifted. qed.

lemma eval_ext (a b : int -> int) base len x :
  (forall i, 0 <= i < len => a (base+i) = b (base+i)) =>
  eval a base len x = eval b base len x.
proof.
move=> H; rewrite /eval; apply BIA.eq_big_int => i Hi /=.
by rewrite (H i Hi).
qed.

lemma eval_shifted (n i : int) (b : int -> int) x :
  0 <= i <= n =>
  eval (shifted n b i) 0 n x =
    x^i * eval b 0 (n-i) x - eval b (n-i) i x.
proof.
move=> [Hi0 Hin].
have Hni : 0 <= n-i by rewrite subr_ge0.
have Hn : n = i+(n-i) by ring.
have Hsplit := eval_split (shifted n b i) 0 i (n-i) x Hi0 Hni.
rewrite -Hn /= in Hsplit.
rewrite Hsplit.
have Hlow : eval (shifted n b i) 0 i x = -eval b (n-i) i x.
+ rewrite /eval BIA.sumrN.
  apply BIA.eq_big_int => k [Hk0 Hki] /=.
  have Hnot : !(i <= k) by rewrite -ltrNge.
  rewrite /shifted /= Hnot /=.
  have -> : n+k-i = n-i+k by ring.
  ring.
have Hhigh : eval (shifted n b i) i (n-i) x = eval b 0 (n-i) x.
+ rewrite /eval; apply BIA.eq_big_int => k [Hk0 Hkn] /=.
  have Hik : i <= i+k by rewrite ler_addl.
  rewrite /shifted Hik /=.
  have -> : i+k-i = k by ring.
  done.
rewrite Hlow Hhigh; ring.
qed.

lemma shifted_evaluation (n i q : int) (b : int -> int) x :
  0 <= i <= n => x^n %% q = (-1) %% q =>
  eval (shifted n b i) 0 n x %% q = (x^i * eval b 0 n x) %% q.
proof.
move=> Hi Hroot.
have [Hi0 Hin] := Hi.
have Hni : 0 <= n-i by rewrite subr_ge0.
have Hn : n = (n-i)+i by ring.
have Hsplit := eval_split b 0 (n-i) i x Hni Hi0.
have Hpow : x^i * x^(n-i) = x^n.
+ rewrite -exprD_nneg; first exact Hi0.
  + exact Hni.
  have -> : i+(n-i) = n by ring.
  done.
have Hform : x^i * eval b 0 n x =
  x^i * eval b 0 (n-i) x + x^n * eval b (n-i) i x.
+ rewrite {1}Hn Hsplit /= mulrDr mulrA Hpow.
  done.
rewrite (eval_shifted n i b x Hi) Hform.
have Hmul := mod_mul_eq (x^n) (eval b (n-i) i x) (-1)
  (eval b (n-i) i x) q Hroot _; first done.
rewrite -(modzDmr (x^i*eval b 0 (n-i) x) (x^n*eval b (n-i) i x) q)
  Hmul modzDmr /=.
by rewrite mulN1r.
qed.

lemma sum_congr q n (f g : int -> int) :
  0 <= n => (forall i, 0 <= i < n => f i %% q = g i %% q) =>
  BIA.bigi predT f 0 n %% q = BIA.bigi predT g 0 n %% q.
proof.
elim: n => [|n Hn IH] Hpoint.
+ by rewrite !BIA.big_geq.
rewrite !BIA.big_int_recr //=.
apply mod_add_eq; last by apply Hpoint; rewrite ltzS.
apply IH => i [Hi0 Hin]; apply Hpoint; split; first exact Hi0.
move=> _; rewrite ltzS; by apply ltrW.
qed.

lemma conv_evaluation_expansion (a b : int -> int) x :
  eval (conv a b) 0 256 x =
    BIA.bigi predT (fun i => a i * eval (shifted 256 b i) 0 256 x) 0 256.
proof.
rewrite /eval /conv /=.
have Hterms :
  (fun k => BIA.bigi predT (fun i => a i * shifted 256 b i k) 0 256 * x^k) =
  (fun k => BIA.bigi predT (fun i => a i * shifted 256 b i k * x^k) 0 256).
+ apply fun_ext => k; by rewrite BIA.mulr_suml.
rewrite Hterms BIA.exchange_big.
apply BIA.eq_big_int => i Hi /=.
rewrite BIA.mulr_sumr.
apply BIA.eq_big_int => k Hk /=.
ring.
qed.

lemma conv_evaluation (a b : int -> int) (x q : int) :
  x^256 %% q = (-1) %% q =>
  eval (conv a b) 0 256 x %% q =
    (eval a 0 256 x * eval b 0 256 x) %% q.
proof.
move=> Hroot; rewrite conv_evaluation_expansion.
have Hproduct : eval a 0 256 x * eval b 0 256 x =
  BIA.bigi predT (fun i => a i * (x^i * eval b 0 256 x)) 0 256.
+ rewrite {1}/eval /= BIA.mulr_suml.
  apply BIA.eq_big_int => i Hi /=; ring.
rewrite Hproduct.
apply sum_congr; first done.
move=> i [Hi0 Hi256].
have Hi : 0 <= i <= 256.
+ split; first exact Hi0.
  move=> _; by apply ltrW.
have H := shifted_evaluation 256 i q b x Hi Hroot.
apply mod_mul_eq; first done.
exact H.
qed.

lemma negacyclic_convolution_eof : true.
proof. trivial. qed.
