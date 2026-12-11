(* M20 core EXTENSION (new file; no frozen file is modified).
   Degree-two leaves of a negacyclic NTT, by parity decomposition.
   - convn: integer negacyclic convolution of length n (generalises the
     frozen NegacyclicConvolution.conv, which is fixed at n = 256);
   - convn_evaluation: evaluation at x with x^n = -1 mod q is multiplicative;
   - conv_even / conv_odd: the even and odd coefficient subsequences of a
     length-256 negacyclic product are length-128 negacyclic products of the
     parity parts of the factors (exact integer identities);
   - residue_product: hence, for g with g^128 = -1 mod q, the residues
     modulo X^2 - g multiply as (a0 + a1 X)(b0 + b1 X) mod X^2 - g;
   - forward_apply_even / forward_apply_odd: a forward layer of even width
     acts identically on the even and on the odd subsequence.
   No modulus, root table or native program is assumed. *)
require import AllCore IntDiv Ring StdOrder StdBigop.
require import PolynomialBlock NegacyclicConvolution Radix2ButterflyAlgebra.
import IntID IntOrder Bigint.

op convn (n : int) (a b : int -> int) (k : int) =
  BIA.bigi predT (fun i => a i * shifted n b i k) 0 n.

lemma convn_256 (a b : int -> int) : convn 256 a b = conv a b.
proof. by rewrite /convn /conv. qed.

lemma convn_evaluation_expansion (n : int) (a b : int -> int) x :
  eval (convn n a b) 0 n x =
    BIA.bigi predT (fun i => a i * eval (shifted n b i) 0 n x) 0 n.
proof.
rewrite /eval /convn /=.
have Hterms :
  (fun k => BIA.bigi predT (fun i => a i * shifted n b i k) 0 n * x^k) =
  (fun k => BIA.bigi predT (fun i => a i * shifted n b i k * x^k) 0 n).
+ apply fun_ext => k; by rewrite BIA.mulr_suml.
rewrite Hterms BIA.exchange_big.
apply BIA.eq_big_int => i Hi /=.
rewrite BIA.mulr_sumr.
apply BIA.eq_big_int => k Hk /=.
ring.
qed.

lemma convn_evaluation (n : int) (a b : int -> int) (x q : int) :
  0 <= n => x^n %% q = (-1) %% q =>
  eval (convn n a b) 0 n x %% q = (eval a 0 n x * eval b 0 n x) %% q.
proof.
move=> Hn Hroot; rewrite convn_evaluation_expansion.
have Hproduct : eval a 0 n x * eval b 0 n x =
  BIA.bigi predT (fun i => a i * (x^i * eval b 0 n x)) 0 n.
+ rewrite {1}/eval /= BIA.mulr_suml.
  apply BIA.eq_big_int => i Hi /=; ring.
rewrite Hproduct.
apply sum_congr; first exact Hn.
move=> i [Hi0 Hin].
have Hi : 0 <= i <= n by smt().
have H := shifted_evaluation n i q b x Hi Hroot.
apply mod_mul_eq; first done.
exact H.
qed.

(* ---------------- parity split of a finite sum ---------------- *)
lemma big_parity (f : int -> int) (n : int) : 0 <= n =>
  BIA.bigi predT f 0 (2 * n) =
  BIA.bigi predT (fun u => f (2 * u)) 0 n + BIA.bigi predT (fun u => f (2 * u + 1)) 0 n.
proof.
elim: n => [|n Hn IH].
+ by rewrite !BIA.big_geq.
rewrite (_ : 2 * (n + 1) = (2 * n + 1) + 1) 1:/#.
rewrite BIA.big_int_recr 1:/# BIA.big_int_recr 1:/# IH.
rewrite (BIA.big_int_recr n 0 (fun u => f (2 * u))) 1:/#.
rewrite (BIA.big_int_recr n 0 (fun u => f (2 * u + 1))) 1:/# /=.
ring.
qed.

op ev (a : int -> int) : int -> int = fun i => a (2 * i).
op od (a : int -> int) : int -> int = fun i => a (2 * i + 1).

lemma eval_add (f g : int -> int) (base len x : int) :
  eval (fun i => f i + g i) base len x = eval f base len x + eval g base len x.
proof. by rewrite /eval -BIA.big_split; apply BIA.eq_big_int => i Hi /=; ring. qed.

lemma neg_bigi (F : int -> int) (n m : int) :
  - BIA.bigi predT F n m = BIA.bigi predT (fun i => - F i) n m.
proof. by rewrite BIA.sumrN. qed.

(* ---------------- even / odd parts of a length-256 product ---------------- *)
lemma conv_even (a b : int -> int) (k : int) : 0 <= k < 128 =>
  conv a b (2 * k) =
    convn 128 (ev a) (ev b) k + shifted 128 (convn 128 (od a) (od b)) 1 k.
proof.
move=> Hk.
rewrite /conv (_ : 256 = 2 * 128) // big_parity // /=.
congr.
+ rewrite /convn; apply BIA.eq_big_int => u [Hu0 Hu1] /=.
  rewrite /ev /shifted.
  case (u <= k) => H.
  - rewrite (_ : 2 * u <= 2 * k) 1:/# /=.
    by rewrite (_ : 2 * k - 2 * u = 2 * (k - u)) 1:/#.
  rewrite (_ : !(2 * u <= 2 * k)) 1:/# /=.
  by rewrite (_ : 256 + 2 * k - 2 * u = 2 * (128 + k - u)) 1:/#.
rewrite /shifted /convn.
case (1 <= k) => Hk1 /=.
+ apply BIA.eq_big_int => u [Hu0 Hu1] /=.
  rewrite /od /shifted.
  case (u <= k - 1) => H.
  - rewrite (_ : 2 * u + 1 <= 2 * k) 1:/# /=.
    by rewrite (_ : 2 * k - (2 * u + 1) = 2 * (k - 1 - u) + 1) 1:/#.
  rewrite (_ : !(2 * u + 1 <= 2 * k)) 1:/# /=.
  by rewrite (_ : 256 + 2 * k - (2 * u + 1) = 2 * (128 + (k - 1) - u) + 1) 1:/#.
have -> : k = 0 by smt().
rewrite neg_bigi; apply BIA.eq_big_int => u [Hu0 Hu1] /=.
rewrite /od /shifted (_ : u <= 127) 1:/# (_ : !(2 * u + 1 <= 0)) 1:/# /=.
rewrite (_ : 256 - (2 * u + 1) = 2 * (127 - u) + 1) 1:/#.
ring.
qed.

lemma conv_odd (a b : int -> int) (k : int) : 0 <= k < 128 =>
  conv a b (2 * k + 1) =
    convn 128 (ev a) (od b) k + convn 128 (od a) (ev b) k.
proof.
move=> Hk.
rewrite /conv (_ : 256 = 2 * 128) // big_parity // /=.
congr.
+ rewrite /convn; apply BIA.eq_big_int => u [Hu0 Hu1] /=.
  rewrite /ev /od /shifted.
  case (u <= k) => H.
  - rewrite (_ : 2 * u <= 2 * k + 1) 1:/# /=.
    by rewrite (_ : 2 * k + 1 - 2 * u = 2 * (k - u) + 1) 1:/#.
  rewrite (_ : !(2 * u <= 2 * k + 1)) 1:/# /=.
  by rewrite (_ : 256 + (2 * k + 1) - 2 * u = 2 * (128 + k - u) + 1) 1:/#.
rewrite /convn; apply BIA.eq_big_int => u [Hu0 Hu1] /=.
rewrite /ev /od /shifted.
case (u <= k) => H.
+ rewrite (_ : 2 * u + 1 <= 2 * k + 1) 1:/# /=.
  by rewrite (_ : 2 * k + 1 - (2 * u + 1) = 2 * (k - u)) 1:/#.
rewrite (_ : !(2 * u + 1 <= 2 * k + 1)) 1:/# /=.
by rewrite (_ : 256 + (2 * k + 1) - (2 * u + 1) = 2 * (128 + k - u)) 1:/#.
qed.

(* ---------------- residues modulo X^2 - g multiply ---------------- *)
lemma residue_product (a b : int -> int) (g q : int) :
  g^128 %% q = (-1) %% q =>
  eval (ev (conv a b)) 0 128 g %% q =
    (eval (ev a) 0 128 g * eval (ev b) 0 128 g +
     g * (eval (od a) 0 128 g * eval (od b) 0 128 g)) %% q /\
  eval (od (conv a b)) 0 128 g %% q =
    (eval (ev a) 0 128 g * eval (od b) 0 128 g +
     eval (od a) 0 128 g * eval (ev b) 0 128 g) %% q.
proof.
move=> Hroot.
split.
+ have E : eval (ev (conv a b)) 0 128 g =
    eval (fun k => convn 128 (ev a) (ev b) k + shifted 128 (convn 128 (od a) (od b)) 1 k) 0 128 g.
  - by apply eval_ext => i Hi /=; rewrite /ev conv_even.
  rewrite E eval_add.
  have C1 := convn_evaluation 128 (ev a) (ev b) g q _ Hroot; first done.
  have S := shifted_evaluation 128 1 q (convn 128 (od a) (od b)) g _ Hroot; first done.
  have C2 := convn_evaluation 128 (od a) (od b) g q _ Hroot; first done.
  apply (mod_add_eq _ _ _ _ q C1).
  rewrite S expr1.
  exact (mod_mul_eq g _ g _ q _ C2).
have E : eval (od (conv a b)) 0 128 g =
  eval (fun k => convn 128 (ev a) (od b) k + convn 128 (od a) (ev b) k) 0 128 g.
+ by apply eval_ext => i Hi /=; rewrite /od conv_odd.
rewrite E eval_add.
apply mod_add_eq.
+ exact (convn_evaluation 128 (ev a) (od b) g q _ Hroot).
exact (convn_evaluation 128 (od a) (ev b) g q _ Hroot).
qed.

(* ---------------- a forward layer acts on each parity class ---------------- *)
lemma parity_div (w i : int) : 0 < w =>
  2 * i %/ (2 * (2 * w)) = i %/ (2 * w) /\ 2 * i %% (2 * (2 * w)) = 2 * (i %% (2 * w)) /\
  (2 * i + 1) %/ (2 * (2 * w)) = i %/ (2 * w) /\
  (2 * i + 1) %% (2 * (2 * w)) = 2 * (i %% (2 * w)) + 1.
proof.
move=> Hw.
have D : 2 * i %/ (2 * (2 * w)) = i %/ (2 * w) by rewrite divzMpl.
have Hm0 := modz_ge0 i (2 * w) _; first smt().
have Hm1 := ltz_pmod i (2 * w) _; first smt().
have Ei := divz_eq i (2 * w).
have E1 : 2 * i + 1 = (i %/ (2 * w)) * (2 * (2 * w)) + (2 * (i %% (2 * w)) + 1).
+ by rewrite {1}Ei; ring.
split; first exact D.
split.
+ have E0 : 2 * i = (i %/ (2 * w)) * (2 * (2 * w)) + 2 * (i %% (2 * w)).
  - by rewrite {1}Ei; ring.
  by rewrite {1}E0 modzMDl modz_small; [rewrite ger0_norm 1:/#; smt() |].
have Hn : `|2 * (2 * w)| = 2 * (2 * w) by rewrite ger0_norm 1:/#.
have Hr : 0 <= 2 * (i %% (2 * w)) + 1 < `|2 * (2 * w)| by rewrite Hn; smt().
split.
+ by rewrite {1}E1 divzMDl 1:/# (divz_small _ _ Hr).
by rewrite {1}E1 modzMDl (modz_small _ _ Hr).
qed.

lemma forward_apply_even (q w : int) (r s : int -> int) : 0 < w =>
  ev (forward_apply q (2 * w) r s) = forward_apply q w r (ev s).
proof.
move=> Hw; apply fun_ext => i; rewrite /ev /forward_apply /=.
have [D [M _]] := parity_div w i Hw.
rewrite D M.
case (i %% (2 * w) < w) => H.
+ rewrite (_ : 2 * (i %% (2 * w)) < 2 * w) 1:/# /=.
  rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + 2 * (i %% (2 * w)) =
               2 * (2 * w * (i %/ (2 * w)) + i %% (2 * w))) 1:/#.
  by rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + 2 * w + 2 * (i %% (2 * w)) =
               2 * (2 * w * (i %/ (2 * w)) + w + i %% (2 * w))) 1:/#.
rewrite (_ : !(2 * (i %% (2 * w)) < 2 * w)) 1:/# /=.
rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + 2 * (i %% (2 * w)) - 2 * w =
             2 * (2 * w * (i %/ (2 * w)) + i %% (2 * w) - w)) 1:/#.
by rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + 2 * (i %% (2 * w)) =
             2 * (2 * w * (i %/ (2 * w)) + i %% (2 * w))) 1:/#.
qed.

lemma forward_apply_odd (q w : int) (r s : int -> int) : 0 < w =>
  od (forward_apply q (2 * w) r s) = forward_apply q w r (od s).
proof.
move=> Hw; apply fun_ext => i; rewrite /od /forward_apply /=.
have [_ [_ [D M]]] := parity_div w i Hw.
rewrite D M.
case (i %% (2 * w) < w) => H.
+ rewrite (_ : 2 * (i %% (2 * w)) + 1 < 2 * w) 1:/# /=.
  rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + (2 * (i %% (2 * w)) + 1) =
               2 * (2 * w * (i %/ (2 * w)) + i %% (2 * w)) + 1) 1:/#.
  by rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + 2 * w + (2 * (i %% (2 * w)) + 1) =
               2 * (2 * w * (i %/ (2 * w)) + w + i %% (2 * w)) + 1) 1:/#.
rewrite (_ : !(2 * (i %% (2 * w)) + 1 < 2 * w)) 1:/# /=.
rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + (2 * (i %% (2 * w)) + 1) - 2 * w =
             2 * (2 * w * (i %/ (2 * w)) + i %% (2 * w) - w) + 1) 1:/#.
by rewrite (_ : 2 * (2 * w) * (i %/ (2 * w)) + (2 * (i %% (2 * w)) + 1) =
             2 * (2 * w * (i %/ (2 * w)) + i %% (2 * w)) + 1) 1:/#.
qed.
