(* M21 core EXTENSION (new file; no frozen file is modified).
   Cubic residues of a product in Z[X]/(X^864 - X^432 + 1), the cubic-leaf
   analogue of M20 TrinomialResidue (pre-registered in PLAN-21 P2 as the extra
   extension needed when the leaves are not quartic):
   - pconv: exact integer product of two length-864 coefficient functions;
     tconv: its exact reduction modulo the trinomial;
   - window / pconv_residue: the stride-3 components of pconv at g are the cubic
     product (mod Y^3 - g) of the components of the factors (exact integers);
   - tconv_residue: if g^288 - g^144 + 1 = 0 mod q, reducing by the trinomial
     does not change those components mod q.
   No modulus, root table or source program is assumed. *)
require import AllCore IntDiv Ring StdOrder StdBigop List.
require import PolynomialBlock StridedRemainder MixedInverse.
import Ring.IntID IntOrder Bigint.

op gz (G : int -> int) (k : int) : int = if 0 <= k < 864 then G k else 0.

op pconv (F G : int -> int) (m : int) : int =
  BIA.bigi predT (fun j => F j * gz G (m - j)) 0 864.

op tconv (F G : int -> int) (i : int) : int =
  pconv F G i +
  (if 432 <= i then pconv F G (i + 432) else - pconv F G (i + 864) - pconv F G (i + 1296)).

op comp (F : int -> int) (s g : int) : int = component_eval F 0 288 3 s g.

op cprod (F G : int -> int) (g r : int) : int =
  BIA.bigi predT (fun s => (if r < s then g else 1) * comp F s g * comp G ((r - s) %% 3) g) 0 3.

lemma eval_zero_terms (a : int -> int) (base len x : int) :
  (forall i, 0 <= i < len => a (base + i) = 0) => eval a base len x = 0.
proof.
move=> H; rewrite /eval BIA.big_seq BIA.big1 //= => i /mem_range Hi /=.
by rewrite H.
qed.

lemma eval_negsum (a b : int -> int) (n x : int) :
  eval (fun i => - a i - b i) 0 n x = - eval a 0 n x - eval b 0 n x.
proof.
have E1 := eval_linear (fun _ => 0) a n x (-1).
have E2 := eval_linear (fun i => 0 + (-1) * a i) b n x (-1).
have Z : eval (fun _ => 0) 0 n x = 0 by apply eval_zero_terms.
have -> : (fun i => - a i - b i) = (fun i => (fun i => 0 + (-1) * a i) i + (-1) * b i).
+ by apply fun_ext => i /=; ring.
by rewrite E2 E1 Z; ring.
qed.

lemma window (G : int -> int) (g c t : int) : 0 <= c <= 288 => 0 <= t < 3 =>
  eval (fun i => gz G (3 * (i - c) + t)) 0 576 g = g^c * eval (fun b => G (3 * b + t)) 0 288 g.
proof.
move=> Hc Ht.
rewrite (_ : 576 = c + (288 + (288 - c))) 1:#ring eval_split 1,2:/# eval_split 1,2:/#.
have Z1 : eval (fun i => gz G (3 * (i - c) + t)) 0 c g = 0.
+ by apply eval_zero_terms => i Hi /=; rewrite /gz ifF 1:/#.
have Z2 : eval (fun i => gz G (3 * (i - c) + t)) (0 + c + 288) (288 - c) g = 0.
+ by apply eval_zero_terms => i Hi /=; rewrite /gz ifF 1:/#.
have M : eval (fun i => gz G (3 * (i - c) + t)) (0 + c) 288 g = eval (fun b => G (3 * b + t)) 0 288 g.
+ rewrite /eval; apply BIA.eq_big_int => i Hi /=.
  rewrite /gz ifT 1:/#.
  by rewrite (_ : 3 * (c + i - c) + t = 3 * i + t) 1:#ring.
by rewrite Z1 Z2 M.
qed.

lemma tconv_residue (F G : int -> int) (g q r : int) : 0 <= r < 3 =>
  (g^288 - g^144 + 1) %% q = 0 =>
  component_eval (tconv F G) 0 288 3 r g %% q =
    eval (fun i => pconv F G (3 * i + r)) 0 576 g %% q.
proof.
move=> Hr HT.
pose p := fun i => pconv F G (3 * i + r).
have L : component_eval (tconv F G) 0 288 3 r g =
  eval p 0 288 g + (g^144 - 1) * eval p 288 144 g - eval p 432 144 g.
+ have -> : component_eval (tconv F G) 0 288 3 r g =
    eval (fun i => p i + (if 144 <= i then p (i + 144) else - p (i + 288) - p (i + 432))) 0 288 g.
  - rewrite /component_eval /eval; apply BIA.eq_big_int => i Hi /=.
    rewrite /tconv /p.
    case (144 <= i) => H144.
    * rewrite ifT 1:/#.
      by rewrite (_ : 3 * (i + 144) + r = 3 * i + r + 432) 1:#ring.
    rewrite ifF 1:/#.
    by rewrite (_ : 3 * (i + 288) + r = 3 * i + r + 864) 1:#ring
               (_ : 3 * (i + 432) + r = 3 * i + r + 1296) 1:#ring.
  rewrite (_ : (fun i => p i + (if 144 <= i then p (i + 144) else - p (i + 288) - p (i + 432))) =
               (fun i => p i + 1 * (if 144 <= i then p (i + 144) else - p (i + 288) - p (i + 432)))).
  - by apply fun_ext => i; ring.
  rewrite eval_linear /=.
  have S : forall (a : int -> int), eval a 0 288 g = eval a 0 144 g + g^144 * eval a 144 144 g.
  - by move=> a; rewrite -eval_split.
  have A : eval (fun i => if 144 <= i then p (i + 144) else - p (i + 288) - p (i + 432)) 0 144 g =
           - eval p 288 144 g - eval p 432 144 g.
  - rewrite -(eval_shift p 288) -(eval_shift p 432) -eval_negsum.
    rewrite /eval; apply BIA.eq_big_int => i Hi /=.
    by rewrite ifF 1:/# (addzC 288) (addzC 432).
  have B : eval (fun i => if 144 <= i then p (i + 144) else - p (i + 288) - p (i + 432)) 144 144 g =
           eval p 288 144 g.
  - rewrite /eval; apply BIA.eq_big_int => i Hi /=.
    by rewrite ifT 1:/# (_ : 144 + i + 144 = 288 + i) 1:#ring.
  rewrite (S (fun i => if 144 <= i then p (i + 144) else - p (i + 288) - p (i + 432))) A B.
  ring.
have R : eval p 0 576 g = eval p 0 288 g + g^288 * eval p 288 144 g + g^432 * eval p 432 144 g.
+ rewrite (_ : 576 = 288 + (144 + 144)) 1:// eval_split 1,2:// eval_split 1,2:// /=.
  rewrite (_ : g^432 = g^288 * g^144); first by rewrite -exprD_nneg.
  ring.
rewrite L R; apply back.
have -> : eval p 0 288 g + (g ^ 144 - 1) * eval p 288 144 g - eval p 432 144 g -
          (eval p 0 288 g + g ^ 288 * eval p 288 144 g + g ^ 432 * eval p 432 144 g) =
          (- eval p 288 144 g - (g^144 + 1) * eval p 432 144 g) * (g^288 - g^144 + 1).
+ rewrite (_ : g^432 = g^288 * g^144); first by rewrite -exprD_nneg.
  rewrite (_ : g^288 = g^144 * g^144); first by rewrite -exprD_nneg.
  ring.
by apply mul0.
qed.

lemma exchange_eval (F G : int -> int) (g r : int) :
  eval (fun i => pconv F G (3 * i + r)) 0 576 g =
  BIA.bigi predT (fun j => F j * eval (fun i => gz G (3 * i + r - j)) 0 576 g) 0 864.
proof.
rewrite /eval /pconv /=.
rewrite (BIA.eq_big_int 0 576 _ (fun i => BIA.bigi predT (fun j => F j * gz G (3 * i + r - j) * g^i) 0 864)).
+ by move=> i Hi /=; rewrite BIA.mulr_suml.
rewrite BIA.exchange_big.
apply BIA.eq_big_int => j Hj /=.
by rewrite BIA.mulr_sumr; apply BIA.eq_big_int => i Hi /=; ring.
qed.

lemma inner_window (G : int -> int) (g r j : int) : 0 <= r < 3 => 0 <= j < 864 =>
  eval (fun i => gz G (3 * i + r - j)) 0 576 g =
    g^(j %/ 3) * ((if r < j %% 3 then g else 1) * comp G ((r - j %% 3) %% 3) g).
proof.
move=> Hr Hj.
have Hs : 0 <= j %% 3 < 3 by smt(modz_ge0 ltz_pmod).
have Hd : j = 3 * (j %/ 3) + j %% 3 by smt(divz_eq).
have Ha : 0 <= j %/ 3 < 288 by smt(divz_ge0 ltz_divLR).
case (r < j %% 3) => Hlt.
+ have Ht : (r - j %% 3) %% 3 = r - j %% 3 + 3.
  - by rewrite -(modzMDr 1) /= modz_small; smt().
  have W := window G g (j %/ 3 + 1) (r - j %% 3 + 3) _ _; first 2 smt().
  have -> : (fun i => gz G (3 * i + r - j)) = (fun i => gz G (3 * (i - (j %/ 3 + 1)) + (r - j %% 3 + 3))).
  - by apply fun_ext => i; congr; smt().
  rewrite W Ht /comp /component_eval /= exprD_nneg 1,2:/# expr1.
  ring.
have Ht : (r - j %% 3) %% 3 = r - j %% 3 by rewrite modz_small; smt().
have W := window G g (j %/ 3) (r - j %% 3) _ _; first 2 smt().
have -> : (fun i => gz G (3 * i + r - j)) = (fun i => gz G (3 * (i - j %/ 3) + (r - j %% 3))).
+ by apply fun_ext => i; congr; smt().
by rewrite W Ht /comp /component_eval /=.
qed.

lemma regroup (h : int -> int) :
  BIA.bigi predT h 0 864 = BIA.bigi predT (fun s => BIA.bigi predT (fun a => h (3 * a + s)) 0 288) 0 3.
proof.
have D := eval_decomposition h 0 288 3 1 _ _; first 2 done.
move: D; rewrite /= expr1z /eval /component_eval /=.
have E1 : BIA.bigi predT (fun i => h i * 1 ^ i) 0 864 = BIA.bigi predT h 0 864.
+ by apply BIA.eq_big_int => i Hi /=; rewrite expr1z.
rewrite E1 => ->.
apply BIA.eq_big_int => s Hs /=.
rewrite expr1z /=.
by apply BIA.eq_big_int => a Ha /=; rewrite expr1z.
qed.

lemma pconv_residue (F G : int -> int) (g r : int) : 0 <= r < 3 =>
  eval (fun i => pconv F G (3 * i + r)) 0 576 g = cprod F G g r.
proof.
move=> Hr.
rewrite exchange_eval.
rewrite (BIA.eq_big_int 0 864 _ (fun j => F j * (g^(j %/ 3) * ((if r < j %% 3 then g else 1) *
           comp G ((r - j %% 3) %% 3) g)))).
+ by move=> j Hj /=; rewrite inner_window.
rewrite regroup /cprod.
apply BIA.eq_big_int => s Hs /=.
have Ed : forall a, (3 * a + s) %/ 3 = a by smt(divzMDl divz_small).
have Em : forall a, (3 * a + s) %% 3 = s by smt(modzMDl modz_small).
rewrite (BIA.eq_big_int 0 288 _ (fun a => ((if r < s then g else 1) * comp G ((r - s) %% 3) g) * (F (3 * a + s) * g^a))).
+ by move=> a Ha /=; rewrite Ed Em; ring.
rewrite -BIA.mulr_sumr /comp /component_eval /eval /=.
ring.
qed.

lemma product_residue (F G : int -> int) (g q r : int) : 0 <= r < 3 =>
  (g^288 - g^144 + 1) %% q = 0 =>
  component_eval (tconv F G) 0 288 3 r g %% q = cprod F G g r %% q.
proof.
move=> Hr HT.
by rewrite (tconv_residue F G g q r Hr HT) pconv_residue.
qed.
