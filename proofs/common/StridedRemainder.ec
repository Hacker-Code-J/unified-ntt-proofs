require import AllCore IntDiv Ring StdBigop.
require import PolynomialBlock.
require QuadraticRemainder.
import IntID Bigint.

(* Each residue class of a coefficient block is a conventional polynomial. *)
op component_eval (a:int -> int) (base blocks stride residue gamma:int) : int =
  eval (fun i => a (base+stride*i+residue)) 0 blocks gamma.

lemma component_one (a:int -> int) (base stride residue gamma:int) :
  component_eval a base 1 stride residue gamma = a (base+residue).
proof. by rewrite /component_eval eval_one /=. qed.

lemma stride_one (a:int -> int) (base blocks gamma:int) :
  component_eval a base blocks 1 0 gamma = eval a base blocks gamma.
proof. by rewrite /component_eval eval_shift /=. qed.

lemma component_congr (a c:int -> int)
    (base child_base blocks stride residue gamma q:int) :
  0<=blocks =>
  (forall i, 0<=i<blocks =>
    a (base+stride*i+residue) %% q = c (child_base+stride*i+residue) %% q) =>
  component_eval a base blocks stride residue gamma %% q =
    component_eval c child_base blocks stride residue gamma %% q.
proof.
move=> Hn Hc; rewrite /component_eval.
apply eval_congr; first exact Hn.
by move=> i Hi; apply Hc.
qed.

lemma component_zero (a:int -> int) (base stride residue gamma:int) :
  component_eval a base 0 stride residue gamma = 0.
proof. by rewrite /component_eval eval_zero. qed.

lemma component_succ (a:int -> int) (base blocks stride residue gamma:int) :
  0<=blocks =>
  component_eval a base (blocks+1) stride residue gamma =
    component_eval a base blocks stride residue gamma+
      a (base+stride*blocks+residue)*gamma^blocks.
proof. by move=> Hn; rewrite /component_eval eval_succ 1:Hn /=. qed.

(* Partition all coefficients by their residue modulo an arbitrary stride. *)
lemma eval_decomposition (a:int -> int) (base blocks stride x:int) :
  0<stride => 0<=blocks =>
  eval a base (stride*blocks) x =
    eval (fun r => component_eval a base blocks stride r (x^stride)) 0 stride x.
proof.
move=> Hd; elim: blocks => [|blocks Hn IH].
+ rewrite /= eval_zero /eval /=.
  rewrite eq_sym; apply BIA.big1 => r Hr /=.
  by rewrite component_zero.
have E : stride*(blocks+1)=stride*blocks+stride by ring.
have Hd0 : 0<=stride by exact (StdOrder.IntOrder.ltrW 0 stride Hd).
have Hlength : 0<=stride*blocks
  by exact (StdOrder.IntOrder.mulr_ge0 stride blocks Hd0 Hn).
rewrite E (eval_split a base (stride*blocks) stride x Hlength Hd0) IH.
rewrite /eval /= BIA.mulr_sumr BIA.sumrD.
apply BIA.eq_big_int => r Hr /=.
rewrite component_succ 1:Hn -exprM.
ring.
qed.

(* A finite sum of polynomial divided differences; no division by x occurs. *)
op strided_quotient (a:int -> int) (base blocks stride gamma x:int) : int =
  BIA.bigi predT (fun r =>
    QuadraticRemainder.divided_difference
      (fun i => a (base+stride*i+r)) 0 blocks gamma (x^stride) * x^r) 0 stride.

lemma strided_remainder (a:int -> int) (base blocks stride gamma x:int) :
  0<stride => 0<=blocks =>
  eval a base (stride*blocks) x =
    (x^stride-gamma)*strided_quotient a base blocks stride gamma x+
      eval (fun r => component_eval a base blocks stride r gamma) 0 stride x.
proof.
move=> Hd Hn; rewrite eval_decomposition 1:Hd 1:Hn.
rewrite /eval /strided_quotient /= BIA.mulr_sumr BIA.sumrD.
apply BIA.eq_big_int => r Hr /=.
have H := QuadraticRemainder.eval_difference
  (fun i => a (base+stride*i+r)) 0 blocks gamma (x^stride) Hn.
rewrite /component_eval.
ring H.
qed.

lemma strided_remainder_mod (a out:int -> int)
    (base outbase blocks stride gamma x q:int) :
  0<stride => 0<=blocks =>
  (forall r, 0<=r<stride =>
    out (outbase+r) %% q = component_eval a base blocks stride r gamma %% q) =>
  eval a base (stride*blocks) x %% q =
    ((x^stride-gamma)*strided_quotient a base blocks stride gamma x+
      eval out outbase stride x) %% q.
proof.
move=> Hd Hn Hcoeff; rewrite (strided_remainder a base blocks stride gamma x Hd Hn).
apply mod_add_eq; first done.
apply eval_congr; first exact (StdOrder.IntOrder.ltrW 0 stride Hd).
by move=> r Hr /=; rewrite Hcoeff.
qed.

(* The correction function is chosen before x.  Both Q and the correction
   term are finite-sum polynomials, so this witnesses divisibility modulo q. *)
lemma remainder_witness (a out:int -> int)
    (base outbase blocks stride gamma q:int) :
  0<stride => 0<=blocks =>
  (forall r, 0<=r<stride =>
    out (outbase+r) %% q = component_eval a base blocks stride r gamma %% q) =>
  exists corrections, forall x,
    eval a base (stride*blocks) x =
      (x^stride-gamma)*strided_quotient a base blocks stride gamma x+
        eval out outbase stride x+q*eval corrections 0 stride x.
proof.
move=> Hd Hn Hcoeff.
exists (fun r => component_eval a base blocks stride r gamma %/ q-
  out (outbase+r) %/ q).
move=> x; rewrite (strided_remainder a base blocks stride gamma x Hd Hn).
have Hsum :
  eval (fun r => component_eval a base blocks stride r gamma) 0 stride x =
    eval out outbase stride x+
    q*eval (fun r => component_eval a base blocks stride r gamma %/ q-
      out (outbase+r) %/ q) 0 stride x.
+ rewrite /eval /= BIA.mulr_sumr BIA.sumrD.
  apply BIA.eq_big_int => r Hr /=.
  have E := QuadraticRemainder.congr_witness
    (component_eval a base blocks stride r gamma) (out (outbase+r)) q _;
    first by rewrite Hcoeff.
  ring E.
rewrite Hsum; ring.
qed.

lemma component_binary_evaluation (a c:int -> int)
    (base child_base half stride root gamma residue q:int) :
  0<=half =>
  (forall i, 0<=i<half =>
    c (child_base+stride*i+residue) %% q =
      (a (base+stride*i+residue)+root*a (base+stride*half+stride*i+residue)) %% q) =>
  gamma^half %% q = root %% q =>
  component_eval c child_base half stride residue gamma %% q =
    component_eval a base (2*half) stride residue gamma %% q.
proof.
move=> Hh Hc Hr; rewrite /component_eval.
apply (block_evaluation (fun i => a (base+stride*i+residue))
  (fun i => c (child_base+stride*i+residue)) 0 0 half root gamma q Hh _ Hr).
move=> i Hi /=.
have E : base+stride*(half+i)+residue=base+stride*half+stride*i+residue by ring.
by rewrite E; apply Hc.
qed.

lemma eval_three (a:int -> int) (base half x:int) :
  0<=half =>
  eval a base (3*half) x =
    eval a base half x+x^half*eval a (base+half) half x+
      (x^half*x^half)*eval a (base+2*half) half x.
proof.
move=> Hh.
have Htwice : 0<=half+half by exact (Int.addz_ge0 half half Hh Hh).
have Esplit : 3*half=half+(half+half) by ring.
rewrite Esplit eval_split 1:Hh 1:Htwice eval_split 1:Hh 1:Hh.
have E : base+half+half=base+2*half by ring.
rewrite E; ring.
qed.

lemma eval_linear_three (a b c:int -> int) (len x root:int) :
  eval (fun i => a i+root*b i+(root*root)*c i) 0 len x =
    eval a 0 len x+root*eval b 0 len x+(root*root)*eval c 0 len x.
proof.
rewrite /eval /= !BIA.mulr_sumr !BIA.sumrD.
apply BIA.eq_big_int => i Hi /=.
ring.
qed.

lemma ternary_evaluation (a c:int -> int)
    (base child_base half root gamma q:int) :
  0<=half =>
  (forall i, 0<=i<half =>
    c (child_base+i) %% q =
      (a (base+i)+root*a (base+half+i)+(root*root)*a (base+2*half+i)) %% q) =>
  gamma^half %% q = root %% q =>
  eval c child_base half gamma %% q = eval a base (3*half) gamma %% q.
proof.
move=> Hh Hc Hr.
have H := eval_congr c
  (fun i => a (base+i)+root*a (base+half+i)+(root*root)*a (base+2*half+i))
  child_base 0 half gamma q Hh _; first by move=> i Hi; apply Hc.
rewrite eval_linear_three !eval_shift in H.
rewrite H (eval_three a base half gamma Hh).
apply mod_add_eq.
+ apply mod_add_eq; first done.
  by apply mod_mul_eq; first rewrite Hr.
apply mod_mul_eq; last done.
by apply mod_mul_eq; rewrite Hr.
qed.

lemma component_ternary_evaluation (a c:int -> int)
    (base child_base half stride root gamma residue q:int) :
  0<=half =>
  (forall i, 0<=i<half =>
    c (child_base+stride*i+residue) %% q =
      (a (base+stride*i+residue)+
       root*a (base+stride*half+stride*i+residue)+
       (root*root)*a (base+2*stride*half+stride*i+residue)) %% q) =>
  gamma^half %% q = root %% q =>
  component_eval c child_base half stride residue gamma %% q =
    component_eval a base (3*half) stride residue gamma %% q.
proof.
move=> Hh Hc Hr; rewrite /component_eval.
apply (ternary_evaluation (fun i => a (base+stride*i+residue))
  (fun i => c (child_base+stride*i+residue)) 0 0 half root gamma q Hh _ Hr).
move=> i Hi /=.
have E1 : base+stride*(half+i)+residue=base+stride*half+stride*i+residue by ring.
have E2 : base+stride*(2*half+i)+residue=base+2*stride*half+stride*i+residue by ring.
by rewrite E1 E2; apply Hc.
qed.
