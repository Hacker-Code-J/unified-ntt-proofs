(* Coefficient identities certify factors over any integer modulus.
   Root powers alone are intentionally not the hypotheses. *)
require import AllCore IntDiv Ring.
require QuadraticRemainder.
import Ring.IntID.

lemma power_twice (x h:int) : 0<=h => x^(2*h)=x^h*x^h.
proof.
move=> Hh.
have E : 2*h=h+h by ring.
by rewrite E exprD_nneg 1:Hh 1:Hh.
qed.

lemma power_thrice (x h:int) : 0<=h => x^(3*h)=x^h*x^h*x^h.
proof.
move=> Hh.
have Hsum : 0<=h+h by exact (Int.addz_ge0 h h Hh Hh).
have E : 3*h=h+(h+h) by ring.
rewrite E exprD_nneg 1:Hh 1:Hsum exprD_nneg 1:Hh 1:Hh.
ring.
qed.

lemma binary_residual (y a c0 c1:int) :
  (y-c0)*(y-c1)-(y*y-a) = -(c0+c1)*y+(c0*c1+a).
proof. ring. qed.

lemma trinomial_residual (y c0 c1:int) :
  (y-c0)*(y-c1)-(y*y-y+1) = -(c0+c1-1)*y+(c0*c1-1).
proof. ring. qed.

lemma ternary_residual (y a c0 c1 c2:int) :
  (y-c0)*(y-c1)*(y-c2)-(y*y*y-a) =
    -(c0+c1+c2)*y*y+(c0*c1+c0*c2+c1*c2)*y-(c0*c1*c2-a).
proof. ring. qed.

lemma binary_factor_mod (q h a c0 c1 x:int) :
  0<=h => (c0+c1) %% q=0 => (c0*c1) %% q=(-a) %% q =>
  (x^(2*h)-a) %% q=((x^h-c0)*(x^h-c1)) %% q.
proof.
move=> Hh Hsum Hprod.
have S := QuadraticRemainder.congr_witness (c0+c1) 0 q _;
  first by rewrite Hsum mod0z.
have P := QuadraticRemainder.congr_witness (c0*c1) (-a) q Hprod.
have E : (x^h-c0)*(x^h-c1) = x^h*x^h-a+
  ((c0*c1 %/ q-(-a) %/ q)-(c0+c1) %/ q*x^h)*q.
+ move: S; rewrite div0z /= => S.
  have Eexpand : (x^h-c0)*(x^h-c1) = x^h*x^h-(c0+c1)*x^h+c0*c1 by ring.
  rewrite Eexpand {1}S {1}P; ring.
by rewrite power_twice 1:Hh E modzMDr.
qed.

lemma trinomial_factor_mod (q h c0 c1 x:int) :
  0<=h => (c0+c1) %% q=1 %% q => (c0*c1) %% q=1 %% q =>
  (x^(2*h)-x^h+1) %% q=((x^h-c0)*(x^h-c1)) %% q.
proof.
move=> Hh Hsum Hprod.
have S := QuadraticRemainder.congr_witness (c0+c1) 1 q Hsum.
have P := QuadraticRemainder.congr_witness (c0*c1) 1 q Hprod.
have E : (x^h-c0)*(x^h-c1) = x^h*x^h-x^h+1+
  ((c0*c1 %/ q-1 %/ q)-((c0+c1) %/ q-1 %/ q)*x^h)*q.
+ have Eexpand : (x^h-c0)*(x^h-c1) = x^h*x^h-(c0+c1)*x^h+c0*c1 by ring.
  rewrite Eexpand {1}S {1}P; ring.
by rewrite power_twice 1:Hh E modzMDr.
qed.

lemma ternary_factor_mod (q h a c0 c1 c2 x:int) :
  0<=h => (c0+c1+c2) %% q=0 =>
  (c0*c1+c0*c2+c1*c2) %% q=0 => (c0*c1*c2) %% q=a %% q =>
  (x^(3*h)-a) %% q=((x^h-c0)*(x^h-c1)*(x^h-c2)) %% q.
proof.
move=> Hh Hsum Hpairs Hprod.
have S := QuadraticRemainder.congr_witness (c0+c1+c2) 0 q _;
  first by rewrite Hsum mod0z.
have T := QuadraticRemainder.congr_witness (c0*c1+c0*c2+c1*c2) 0 q _;
  first by rewrite Hpairs mod0z.
have P := QuadraticRemainder.congr_witness (c0*c1*c2) a q Hprod.
have E : (x^h-c0)*(x^h-c1)*(x^h-c2) = x^h*x^h*x^h-a+
  (-(c0+c1+c2) %/ q*x^h*x^h+
    (c0*c1+c0*c2+c1*c2) %/ q*x^h-(c0*c1*c2 %/ q-a %/ q))*q.
+ move: S T; rewrite div0z /= => S T.
  have Eexpand : (x^h-c0)*(x^h-c1)*(x^h-c2) =
    x^h*x^h*x^h-(c0+c1+c2)*x^h*x^h+
    (c0*c1+c0*c2+c1*c2)*x^h-c0*c1*c2 by ring.
  rewrite Eexpand {1}S {1}T {1}P; ring.
by rewrite power_thrice 1:Hh E modzMDr.
qed.
