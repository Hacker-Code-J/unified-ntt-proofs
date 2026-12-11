require import AllCore IntDiv Ring StdBigop.
import IntID Bigint.

(* Conventional polynomial evaluation of a contiguous coefficient block.
   The result is an integer; congruences are stated explicitly by callers. *)
op eval (a : int -> int) (base len x : int) : int =
  BIA.bigi predT (fun i => a (base+i) * x^i) 0 len.

lemma eval_zero (a : int -> int) (base x : int) :
  eval a base 0 x = 0.
proof. by rewrite /eval BIA.big_geq. qed.

lemma eval_one (a : int -> int) (base x : int) :
  eval a base 1 x = a base.
proof. by rewrite /eval BIA.big_int1 /= expr0 /=. qed.

lemma eval_succ (a : int -> int) (base len x : int) :
  0 <= len =>
  eval a base (len+1) x = eval a base len x + a (base+len)*x^len.
proof. by move=> Hlen; rewrite /eval BIA.big_int_recr. qed.

lemma eval_split (a : int -> int) (base m n x : int) :
  0 <= m => 0 <= n =>
  eval a base (m+n) x =
    eval a base m x + x^m * eval a (base+m) n x.
proof.
move=> Hl Hr; rewrite /eval (BIA.big_cat_int m) 1:Hl 1:/#.
congr.
rewrite -(add0r m) BIA.big_addn /=
  (_ : m+n-m=n) 1:/# BIA.mulr_sumr.
apply BIA.eq_big_int => i Hi /=.
rewrite exprD_nneg 1:/# 1:Hl.
have -> : base+(i+m) = base+m+i by ring.
ring.
qed.

lemma eval_linear (a b : int -> int) (len x r : int) :
  eval (fun i => a i + r*b i) 0 len x =
    eval a 0 len x + r * eval b 0 len x.
proof.
rewrite /eval /= BIA.mulr_sumr BIA.sumrD.
apply BIA.eq_big_int => i Hi /=.
ring.
qed.

lemma eval_shift (a : int -> int) (base len x : int) :
  eval (fun i => a (base+i)) 0 len x = eval a base len x.
proof. by rewrite /eval /=. qed.

lemma eval_remainder (a : int -> int) (base width root x : int) :
  0 <= width =>
  eval a base (2*width) x =
    (x^width-root) * eval a (base+width) width x +
    eval (fun i => a (base+i) + root*a (base+width+i)) 0 width x.
proof.
move=> Hw.
rewrite (_ : 2*width=width+width) 1:/# eval_split 1:Hw 1:Hw.
rewrite eval_linear (eval_shift a base width x)
  (eval_shift a (base+width) width x).
ring.
qed.

lemma mod_add_eq (a b c d q : int) :
  a %% q = c %% q => b %% q = d %% q =>
  (a+b) %% q = (c+d) %% q.
proof.
move=> Ha Hb.
by rewrite -(modzDm a b q) -(modzDm c d q) Ha Hb.
qed.

lemma mod_mul_eq (a b c d q : int) :
  a %% q = c %% q => b %% q = d %% q =>
  (a*b) %% q = (c*d) %% q.
proof.
move=> Ha Hb.
by rewrite -(modzMm a b q) -(modzMm c d q) Ha Hb.
qed.

lemma eval_congr (a b : int -> int) (abase bbase len x q : int) :
  0 <= len =>
  (forall i, 0 <= i < len => a (abase+i) %% q = b (bbase+i) %% q) =>
  eval a abase len x %% q = eval b bbase len x %% q.
proof.
elim: len => [|len Hlen IH] Hpoint.
+ by rewrite !eval_zero.
rewrite !eval_succ 1,2:Hlen.
have Heval := IH _; first by move=> i Hi; apply Hpoint; smt().
have Hlast := Hpoint len _; first smt().
apply mod_add_eq; first exact Heval.
by apply mod_mul_eq.
qed.

(* The right summand is the child remainder polynomial.  The first summand
   exhibits a quotient witness for the parent minus child modulo q. *)
lemma block_remainder (a c : int -> int)
    (base child_base width root x q : int) :
  0 <= width =>
  (forall i, 0 <= i < width =>
    c (child_base+i) %% q =
      (a (base+i) + root*a (base+width+i)) %% q) =>
  eval a base (2*width) x %% q =
    ((x^width-root) * eval a (base+width) width x +
      eval c child_base width x) %% q.
proof.
move=> Hw Hc.
rewrite (eval_remainder a base width root x Hw).
have H := eval_congr c
  (fun i => a (base+i) + root*a (base+width+i))
  child_base 0 width x q Hw _; first by move=> i Hi; apply Hc.
apply mod_add_eq; first done.
by rewrite H.
qed.

lemma block_evaluation (a c : int -> int)
    (base child_base width root x q : int) :
  0 <= width =>
  (forall i, 0 <= i < width =>
    c (child_base+i) %% q =
      (a (base+i) + root*a (base+width+i)) %% q) =>
  x^width %% q = root %% q =>
  eval c child_base width x %% q = eval a base (2*width) x %% q.
proof.
move=> Hw Hc Hroot.
rewrite (block_remainder a c base child_base width root x q Hw Hc).
have Hz : (x^width-root) %% q = 0.
+ by rewrite -modzBm Hroot subrr mod0z.
rewrite -(modzDml ((x^width-root)*eval a (base+width) width x)
  (eval c child_base width x) q).
by rewrite -(modzMml (x^width-root) (eval a (base+width) width x) q) Hz /=.
qed.
