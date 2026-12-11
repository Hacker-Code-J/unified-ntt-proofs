(* A reference split path acts on coefficients, not assumed evaluations. *)
require import AllCore IntDiv List Ring.
require import PolynomialBlock StridedRemainder.
import Ring.IntID.

type instruction = int * int * int.

op collapse (q stride:int) (e:instruction) (a:int -> int) : int -> int =
  fun j => (a j+e.`3*a (j+stride*e.`2)+
    (if e.`1=3 then e.`3*e.`3*a (j+2*stride*e.`2) else 0)) %% q.

op execute (q stride:int) (a:int -> int) (path:instruction list) : int -> int =
  with path = [] => a
  with path = e::rest => execute q stride (collapse q stride e a) rest.

op path_valid (q gamma blocks:int) (path:instruction list) : bool =
  with path = [] => blocks=1
  with path = e::rest =>
    (e.`1=2 \/ e.`1=3) /\ 0<e.`2 /\ blocks=e.`1*e.`2 /\
    gamma^e.`2 %% q=e.`3 %% q /\ path_valid q gamma e.`2 rest.

lemma execute_nil (q stride:int) (a:int -> int) : execute q stride a [] = a.
proof. by simplify. qed.
lemma execute_cons (q stride:int) (a:int -> int) (e:instruction) (rest:instruction list) :
  execute q stride a (e::rest)=execute q stride (collapse q stride e a) rest.
proof. by simplify. qed.
lemma path_valid_nil (q gamma blocks:int) : path_valid q gamma blocks [] = (blocks=1).
proof. by simplify. qed.
lemma path_valid_cons (q gamma blocks:int) (e:instruction) (rest:instruction list) :
  path_valid q gamma blocks (e::rest) =
    ((e.`1=2 \/ e.`1=3) /\ 0<e.`2 /\ blocks=e.`1*e.`2 /\
     gamma^e.`2 %% q=e.`3 %% q /\ path_valid q gamma e.`2 rest).
proof. by simplify. qed.

op coefficient_contract (q stride:int) (e:instruction) (a c:int -> int) =
  forall i residue, 0<=i<e.`2 => 0<=residue<stride =>
    c (stride*i+residue) %% q =
      (a (stride*i+residue)+e.`3*a (stride*i+residue+stride*e.`2)+
        (if e.`1=3 then e.`3*e.`3*a (stride*i+residue+2*stride*e.`2)
         else 0)) %% q.

lemma collapse_contract (q stride:int) (e:instruction) (a:int -> int) :
  coefficient_contract q stride e a (collapse q stride e a).
proof. by rewrite /coefficient_contract /collapse; move=> i r Hi Hr; rewrite modz_mod. qed.

lemma contract_component (q stride gamma:int) (e:instruction) (a c:int -> int)
    (residue:int) :
  (e.`1=2 \/ e.`1=3) => 0<e.`2 => 0<=residue<stride =>
  coefficient_contract q stride e a c => gamma^e.`2 %% q=e.`3 %% q =>
  component_eval c 0 e.`2 stride residue gamma %% q =
    component_eval a 0 (e.`1*e.`2) stride residue gamma %% q.
proof.
move=> Har Hhalf Hr Hcoeff Hroot.
have Hh : 0<=e.`2 by exact (StdOrder.IntOrder.ltrW 0 e.`2 Hhalf).
case: Har => Har.
+ rewrite Har.
  apply (component_binary_evaluation a c 0 0 e.`2 stride e.`3 gamma residue q Hh _ Hroot).
  move=> i Hi; have H := Hcoeff i residue Hi Hr.
  have E : stride*i+residue+stride*e.`2=stride*e.`2+stride*i+residue by ring.
  by move: H; rewrite Har E /=.
rewrite Har.
apply (component_ternary_evaluation a c 0 0 e.`2 stride e.`3 gamma residue q Hh _ Hroot).
move=> i Hi; have H := Hcoeff i residue Hi Hr.
have E1 : stride*i+residue+stride*e.`2=stride*e.`2+stride*i+residue by ring.
have E2 : stride*i+residue+2*stride*e.`2=2*stride*e.`2+stride*i+residue by ring.
by move: H; rewrite Har E1 E2 /=.
qed.

lemma collapse_component (q stride gamma:int) (e:instruction) (a:int -> int)
    (residue:int) :
  (e.`1=2 \/ e.`1=3) => 0<e.`2 => 0<=residue<stride =>
  gamma^e.`2 %% q=e.`3 %% q =>
  component_eval (collapse q stride e a) 0 e.`2 stride residue gamma %% q =
    component_eval a 0 (e.`1*e.`2) stride residue gamma %% q.
proof.
move=> Ha Hh Hr Hroot.
exact (contract_component q stride gamma e a (collapse q stride e a) residue
  Ha Hh Hr (collapse_contract q stride e a) Hroot).
qed.

lemma execute_component (q stride gamma blocks:int) (path:instruction list)
    (a:int -> int) (residue:int) :
  path_valid q gamma blocks path => 0<=residue<stride =>
  execute q stride a path residue %% q =
    component_eval a 0 blocks stride residue gamma %% q.
proof.
elim: path a blocks => [|e rest IH] a blocks Hpath Hr.
+ move: Hpath; rewrite path_valid_nil => ->.
  by rewrite execute_nil component_one /=.
move: Hpath; rewrite path_valid_cons.
move=> [Ha [Hh [Hblocks [Hroot Hrest]]]].
rewrite execute_cons (IH (collapse q stride e a) e.`2 Hrest Hr).
rewrite Hblocks.
exact (collapse_component q stride gamma e a residue Ha Hh Hr Hroot).
qed.

lemma execute_remainder_witness (q stride gamma blocks:int) (path:instruction list)
    (a:int -> int) :
  0<stride => 0<=blocks => path_valid q gamma blocks path =>
  exists corrections, forall x,
    eval a 0 (stride*blocks) x =
      (x^stride-gamma)*strided_quotient a 0 blocks stride gamma x+
        eval (execute q stride a path) 0 stride x+q*eval corrections 0 stride x.
proof.
move=> Hd Hn Hpath.
apply (remainder_witness a (execute q stride a path) 0 0 blocks stride gamma q Hd Hn).
by move=> residue Hr; apply execute_component.
qed.

(* External source states can satisfy these coefficient contracts without
   being defined by the reference interpreter. *)
op first_state (states:(int -> int) list) = head (fun (_:int) => 0) states.
op final_state (states:(int -> int) list) = last (fun (_:int) => 0) states.

op trace_contract (q stride:int) (path:instruction list) (states:(int -> int) list) =
  with path = [] => size states=1
  with path = e::rest =>
    2<=size states /\
    coefficient_contract q stride e (first_state states) (first_state (behead states)) /\
    trace_contract q stride rest (behead states).

lemma trace_contract_nil (q stride:int) (states:(int -> int) list) :
  trace_contract q stride [] states = (size states=1).
proof. by simplify. qed.
lemma trace_contract_cons (q stride:int) (e:instruction) (rest:instruction list)
    (states:(int -> int) list) :
  trace_contract q stride (e::rest) states =
    (2<=size states /\
     coefficient_contract q stride e (first_state states) (first_state (behead states)) /\
     trace_contract q stride rest (behead states)).
proof. by simplify. qed.

lemma trace_component (q stride gamma blocks:int) (path:instruction list)
    (states:(int -> int) list) (residue:int) :
  path_valid q gamma blocks path => trace_contract q stride path states =>
  0<=residue<stride =>
  final_state states residue %% q =
    component_eval (first_state states) 0 blocks stride residue gamma %% q.
proof.
elim: path states blocks => [|e rest IH] states blocks Hvalid Htrace Hr.
+ move: Hvalid Htrace; rewrite path_valid_nil trace_contract_nil => -> Hsize.
  move: Hsize; rewrite size_eq1 => -[a ->].
  by rewrite /first_state /final_state /= component_one /=.
move: Hvalid; rewrite path_valid_cons.
move=> [Ha [Hh [Hblocks [Hroot Hrest]]]].
move: Htrace; rewrite trace_contract_cons.
case: states => [|a states]; first by rewrite /=; smt().
case: states => [|b states]; first by rewrite /=; smt().
rewrite /first_state !behead_cons !head_cons /=.
move=> [_ [Hcoeff Htail]].
have Hnext := IH (b::states) e.`2 Hrest Htail Hr.
have Hedge := contract_component q stride gamma e a b residue Ha Hh Hr Hcoeff Hroot.
rewrite Hblocks.
move: Hnext; rewrite /final_state !last_cons /first_state head_cons.
by move=> ->.
qed.

lemma trace_remainder_witness (q stride gamma blocks:int) (path:instruction list)
    (states:(int -> int) list) :
  0<stride => 0<=blocks => path_valid q gamma blocks path =>
  trace_contract q stride path states =>
  exists corrections, forall x,
    eval (first_state states) 0 (stride*blocks) x =
      (x^stride-gamma)*strided_quotient (first_state states) 0 blocks stride gamma x+
        eval (final_state states) 0 stride x+q*eval corrections 0 stride x.
proof.
move=> Hd Hn Hpath Htrace.
apply (remainder_witness (first_state states) (final_state states) 0 0 blocks stride gamma q Hd Hn).
by move=> residue Hr; apply (trace_component q stride gamma blocks path states residue).
qed.

lemma integer_power_step (x n:int) : 0<n => x^n=x*x^(n-1).
proof.
move=> Hn.
have Hge : 0<=n-1 by smt().
have E : n=(n-1)+1 by ring.
by rewrite E exprS 1:Hge.
qed.
hint simplify expr0@1.
hint simplify integer_power_step@1.
