(* Coordinate bridges for externally supplied coefficient states.  These
   contracts constrain coefficients, never assume their evaluated values. *)
require import AllCore IntDiv List Ring.
require import PolynomialBlock StridedRemainder SplitTreeSemantics.
import Ring.IntID.

op slice (a:int -> int) (base:int) : int -> int = fun j => a (base+j).

op edge_contract (q radix width parentbase childbase z:int)
    (a c:int -> int) =
  forall j, 0<=j<width =>
    c (childbase+j) %% q =
      (a (parentbase+j)+z*a (parentbase+width+j)+
        (if radix=3 then z*z*a (parentbase+2*width+j) else 0)) %% q.

lemma packed_index (d h i r:int) :
  0<d => 0<h => 0<=i<h => 0<=r<d => 0<=d*i+r<d*h.
proof.
move=> Hd Hh [Hi0 Hih] [Hr0 Hrd].
have Hd0 : 0<=d by exact (StdOrder.IntOrder.ltrW 0 d Hd).
have Hprod : 0<=d*i by exact (StdOrder.IntOrder.mulr_ge0 d i Hd0 Hi0).
have Hlow : 0<=d*i+r by exact (Int.addz_ge0 (d*i) r Hprod Hr0).
have Hnext : i+1<=h by smt().
have Hupper : d*(i+1)<=d*h
  by exact (StdOrder.IntOrder.ler_wpmul2l d Hd0 (i+1) h Hnext).
have E : d*(i+1)=d*i+d by ring.
by move: Hupper; rewrite E; smt().
qed.

lemma edge_to_coefficient_contract
    (q radix width parentbase childbase z d h:int) (a c:int -> int) :
  0<d => 0<h => width=d*h =>
  edge_contract q radix width parentbase childbase z a c =>
  coefficient_contract q d (radix,h,z) (slice a parentbase) (slice c childbase).
proof.
move=> Hd Hh -> Hedge.
rewrite /coefficient_contract /slice /=.
move=> i r Hi Hr.
have H := Hedge (d*i+r) (packed_index d h i r Hd Hh Hi Hr).
have E1 : parentbase+d*h+(d*i+r)=parentbase+(d*i+r+d*h) by ring.
have E2 : parentbase+2*(d*h)+(d*i+r)=parentbase+(d*i+r+2*d*h) by ring.
by move: H; rewrite E1 E2.
qed.

lemma edge_root_congr (q radix width parentbase childbase z z':int)
    (a c:int -> int) :
  z %% q=z' %% q =>
  edge_contract q radix width parentbase childbase z a c =>
  edge_contract q radix width parentbase childbase z' a c.
proof.
move=> Hz Hedge j Hj.
rewrite (Hedge j Hj).
apply mod_add_eq.
+ apply mod_add_eq; first done.
  by apply mod_mul_eq.
case: (radix=3) => Hrad /=; last done.
apply mod_mul_eq; last done.
by apply mod_mul_eq.
qed.

(* Normalization may replace the last observed buffer without inventing an
   extra split instruction.  Only the selected child's coefficients matter. *)
lemma edge_output_congr (q radix width parentbase childbase z:int)
    (a raw out:int -> int) :
  edge_contract q radix width parentbase childbase z a raw =>
  (forall j, 0<=j<width => out (childbase+j) %% q=raw (childbase+j) %% q) =>
  edge_contract q radix width parentbase childbase z a out.
proof. by move=> Hedge Hout j Hj; rewrite (Hout j Hj); apply Hedge. qed.

lemma binary_edge (q width parentbase childbase z:int) (a c:int -> int) :
  (forall j, 0<=j<width => c (childbase+j) %% q=
    (a (parentbase+j)+z*a (parentbase+width+j)) %% q) =>
  edge_contract q 2 width parentbase childbase z a c.
proof. by rewrite /edge_contract /=. qed.

lemma ternary_edge (q width parentbase childbase z:int) (a c:int -> int) :
  (forall j, 0<=j<width => c (childbase+j) %% q=
    (a (parentbase+j)+z*a (parentbase+width+j)+
      z*z*a (parentbase+2*width+j)) %% q) =>
  edge_contract q 3 width parentbase childbase z a c.
proof. by rewrite /edge_contract /=. qed.

(* Both roots are explicit: this also covers the initial NTRU pair z,1-z. *)
lemma linear_selected_edge (q width base z0 z1 side:int) (a c:int -> int) :
  (side=0 \/ side=1) =>
  (forall j, 0<=j<width =>
    c (base+j) %% q=(a (base+j)+z0*a (base+width+j)) %% q /\
    c (base+width+j) %% q=(a (base+j)+z1*a (base+width+j)) %% q) =>
  edge_contract q 2 width base (base+side*width) (if side=0 then z0 else z1) a c.
proof.
move=> Hside Hpair; apply binary_edge.
case: Hside => -> /= j Hj; have H := Hpair j Hj; by smt().
qed.

lemma binary_selected_edge (q width base z side:int) (a c:int -> int) :
  (side=0 \/ side=1) =>
  (forall j, 0<=j<width =>
    c (base+j) %% q=(a (base+j)+z*a (base+width+j)) %% q /\
    c (base+width+j) %% q=(a (base+j)-z*a (base+width+j)) %% q) =>
  edge_contract q 2 width base (base+side*width) (if side=0 then z else -z) a c.
proof.
move=> Hside Hpair.
apply (linear_selected_edge q width base z (-z) side a c Hside).
move=> j Hj; have [Hlow Hhigh] := Hpair j Hj.
split; first exact Hlow.
have E : a (base+j)+(-z)*a (base+width+j)=a (base+j)-z*a (base+width+j) by ring.
by rewrite E.
qed.

lemma trace_singleton (q d:int) (a:int -> int) :
  trace_contract q d [] [a].
proof. by rewrite trace_contract_nil /=. qed.

lemma trace_cons_intro (q d:int) (e:instruction) (path:instruction list)
    (a b:int -> int) (rest:(int -> int) list) :
  coefficient_contract q d e a b => trace_contract q d path (b::rest) =>
  trace_contract q d (e::path) (a::b::rest).
proof.
move=> Hedge Htail.
rewrite trace_contract_cons /first_state /=.
have Hsize : 0<=size rest by exact (size_ge0 rest).
by smt().
qed.

lemma trace_reference (q d gamma blocks:int) (path:instruction list)
    (states:(int -> int) list) (r:int) :
  path_valid q gamma blocks path => trace_contract q d path states =>
  0<=r<d =>
  final_state states r %% q=execute q d (first_state states) path r %% q.
proof.
move=> Hpath Htrace Hr.
rewrite (execute_component q d gamma blocks path (first_state states) r Hpath Hr).
exact (trace_component q d gamma blocks path states r Hpath Htrace Hr).
qed.

lemma binary_side_cases (side:int) : 0<=side<2 => side=0 \/ side=1.
proof.
move=> [Hnonnegative Htwo].
have Hone : side<=1 by move: Htwo; rewrite -ltzS /=.
move: Hone; rewrite lez_eqVlt => -[Hequal|Hless].
+ by right.
left; by move: Hless; rewrite (ltn1 side Hnonnegative).
qed.
