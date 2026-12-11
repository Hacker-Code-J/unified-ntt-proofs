require import AllCore IntDiv Ring StdBigop.
require import PolynomialBlock.
import IntID Bigint.

(* Conventional evaluation of one parity of a coefficient block. *)
op component_eval (a:int -> int) (base pairs parity gamma:int) : int =
  eval (fun i => a (base+2*i+parity)) 0 pairs gamma.

lemma component_one (a:int -> int) (base parity gamma:int) :
  component_eval a base 1 parity gamma = a (base+parity).
proof. by rewrite /component_eval eval_one /=. qed.

lemma component_congr (a c:int -> int) (base child_base pairs parity gamma q:int) :
  0<=pairs =>
  (forall i, 0<=i<pairs =>
    a (base+2*i+parity) %% q = c (child_base+2*i+parity) %% q) =>
  component_eval a base pairs parity gamma %% q =
    component_eval c child_base pairs parity gamma %% q.
proof.
move=> Hn Hc; rewrite /component_eval.
apply eval_congr; first exact Hn.
by move=> i Hi; apply Hc.
qed.

lemma component_block_evaluation (a c:int -> int)
    (base child_base half root gamma parity q:int) :
  0<=half =>
  (forall i, 0<=i<half =>
    c (child_base+2*i+parity) %% q =
      (a (base+2*i+parity) + root*a (base+2*half+2*i+parity)) %% q) =>
  gamma^half %% q = root %% q =>
  component_eval c child_base half parity gamma %% q =
    component_eval a base (2*half) parity gamma %% q.
proof.
move=> Hh Hc Hr; rewrite /component_eval.
apply (block_evaluation (fun i => a (base+2*i+parity))
  (fun i => c (child_base+2*i+parity)) 0 0 half root gamma q Hh _ Hr).
move=> i Hi /=.
have E : base+2*(half+i)+parity=base+2*half+2*i+parity by ring.
by rewrite E; apply Hc.
qed.

lemma eval_even_odd (a:int -> int) (base pairs x:int) :
  0<=pairs =>
  eval a base (2*pairs) x =
    component_eval a base pairs 0 (x*x) +
      x*component_eval a base pairs 1 (x*x).
proof.
elim: pairs => [|pairs Hp IH].
+ by rewrite /component_eval !eval_zero /=.
rewrite (_ : 2*(pairs+1)=(2*pairs+1)+1) 1:/#
  !eval_succ 1,2:/# IH /component_eval !eval_succ 1,2:Hp /=.
rewrite exprS 1:/# exprMn 1:Hp
  (_ : 2*pairs=pairs+pairs) 1:/# exprD_nneg 1:Hp 1:Hp.
have E : base+(pairs+pairs)+1=base+2*pairs+1 by ring.
have E' : base+(pairs+pairs+1)=base+2*pairs+1 by ring.
rewrite E E'.
ring.
qed.

(* This finite sum is a polynomial in x, including at x=gamma. *)
op geometric (x gamma n:int) : int =
  BIA.bigi predT (fun i => x^(n-1-i)*gamma^i) 0 n.

lemma geometric_zero (x gamma:int) : geometric x gamma 0 = 0.
proof. by rewrite /geometric BIA.big_geq. qed.

lemma geometric_succ (x gamma n:int) :
  0<=n => geometric x gamma (n+1)=x*geometric x gamma n+gamma^n.
proof.
move=> Hn; rewrite /geometric BIA.big_int_recr 1:Hn /=.
rewrite expr0 /= BIA.mulr_sumr.
congr.
apply BIA.eq_big_int => i Hi /=.
have En : n-i=(n-1-i)+1 by ring.
rewrite En exprS 1:/#.
ring.
qed.

lemma power_difference (x gamma n:int) :
  0<=n => x^n-gamma^n=(x-gamma)*geometric x gamma n.
proof.
elim: n => [|n Hn IH].
+ by rewrite !expr0 geometric_zero /=.
rewrite !exprS 1,2:Hn geometric_succ 1:Hn.
ring IH.
qed.

op divided_difference (a:int -> int) (base len gamma x:int) : int =
  BIA.bigi predT (fun i => a (base+i)*geometric x gamma i) 0 len.

lemma eval_difference (a:int -> int) (base len gamma x:int) :
  0<=len =>
  eval a base len x-eval a base len gamma =
    (x-gamma)*divided_difference a base len gamma x.
proof.
move=> Hn; rewrite /eval /divided_difference BIA.sumrB BIA.mulr_sumr.
apply BIA.eq_big_int => i Hi /=.
have H := power_difference x gamma i _; first smt().
ring H.
qed.

op quadratic_quotient (a:int -> int) (base pairs gamma x:int) : int =
  divided_difference (fun i => a (base+2*i)) 0 pairs gamma (x*x) +
    x*divided_difference (fun i => a (base+2*i+1)) 0 pairs gamma (x*x).

lemma quadratic_remainder (a:int -> int) (base pairs gamma x:int) :
  0<=pairs =>
  eval a base (2*pairs) x =
    (x*x-gamma)*quadratic_quotient a base pairs gamma x +
      component_eval a base pairs 0 gamma +
      x*component_eval a base pairs 1 gamma.
proof.
move=> Hn; rewrite eval_even_odd 1:Hn /quadratic_quotient /component_eval /=.
have E0 := eval_difference (fun i => a (base+2*i)) 0 pairs gamma (x*x) Hn.
have E1 := eval_difference (fun i => a (base+2*i+1)) 0 pairs gamma (x*x) Hn.
ring E0 E1.
qed.

lemma quadratic_remainder_mod (a:int -> int) (base pairs gamma x q r0 r1:int) :
  0<=pairs =>
  r0 %% q = component_eval a base pairs 0 gamma %% q =>
  r1 %% q = component_eval a base pairs 1 gamma %% q =>
  eval a base (2*pairs) x %% q =
    ((x*x-gamma)*quadratic_quotient a base pairs gamma x+r0+x*r1) %% q.
proof.
move=> Hn H0 H1; rewrite (quadratic_remainder a base pairs gamma x Hn).
apply mod_add_eq.
+ apply mod_add_eq; first done.
  by rewrite H0.
apply mod_mul_eq; first done.
by rewrite H1.
qed.

lemma congr_witness (a b q:int) :
  a %% q = b %% q => a=b+q*(a %/ q-b %/ q).
proof.
move=> H.
have E0 := divz_eq a q; have E1 := divz_eq b q.
rewrite H in E0.
ring E0 E1.
qed.

(* The correction coefficients do not depend on x.  Q is the explicit
   finite-sum polynomial above, so this is a quotient witness modulo q,
   not merely equality of polynomial functions over a finite field. *)
lemma quadratic_remainder_witness (a:int -> int) (base pairs gamma q r0 r1:int) :
  0<=pairs =>
  r0 %% q = component_eval a base pairs 0 gamma %% q =>
  r1 %% q = component_eval a base pairs 1 gamma %% q =>
  exists k0 k1, forall x,
    eval a base (2*pairs) x =
      (x*x-gamma)*quadratic_quotient a base pairs gamma x+r0+x*r1+
        q*(k0+x*k1).
proof.
move=> Hn H0 H1.
have E0 := congr_witness (component_eval a base pairs 0 gamma) r0 q _;
  first by rewrite H0.
have E1 := congr_witness (component_eval a base pairs 1 gamma) r1 q _;
  first by rewrite H1.
exists (component_eval a base pairs 0 gamma %/ q-r0 %/ q).
exists (component_eval a base pairs 1 gamma %/ q-r1 %/ q).
move=> x; rewrite (quadratic_remainder a base pairs gamma x Hn).
ring E0 E1.
qed.
