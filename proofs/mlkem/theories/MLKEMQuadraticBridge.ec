(* Adapt one shared butterfly stage to each parity polynomial. *)
require import AllCore IntDiv Ring.
require import BArray512 MLKEMLayer QuadraticRemainder.

op coefficient_stage (a c:BArray512.t) (width count:int) (rs:int -> int) =
  forall b, 0<=b<count => forall j, 0<=j<width =>
    observe c (2*width*b+j) %% 3329 =
      (observe a (2*width*b+j)+observe a (2*width*b+width+j)*rs b) %% 3329 /\
    observe c (2*width*b+width+j) %% 3329 =
      (observe a (2*width*b+j)-observe a (2*width*b+width+j)*rs b) %% 3329.

lemma path_geometry (half count k:int) :
  0<half => 4*half*count=256 => 0<=k<128 =>
  0<=k %/ (2*half)<count /\ 0<=(k %/ half) %% 2<2 /\
  2*half*(k %/ half)=4*half*(k %/ (2*half))+2*half*((k %/ half) %% 2).
proof.
move=> Hh Hn Hk.
have Hp : 0<2*half by smt().
have Hlo : 0<=k %/ (2*half) by rewrite divz_ge0 //; smt().
have Hhi : k %/ (2*half)<count by rewrite ltz_divLR //; smt().
have Hmod : 0<=(k %/ half) %% 2<2 by smt(modz_ge0 ltz_pmod).
have Hdiv : k %/ (2*half)=(k %/ half) %/ 2.
+ rewrite (_ : 2*half=half*2) 1:/# divz_mulp; smt().
have Heq := divz_eq (k %/ half) 2.
split; first smt().
split; first exact Hmod.
rewrite Hdiv {1}Heq; ring.
qed.

lemma component_pair (a c:BArray512.t) (half count b i parity:int) (rs:int -> int) :
  coefficient_stage a c (2*half) count rs =>
  0<=b<count => 0<=i<half => 0<=parity<2 =>
  observe c (4*half*b+2*i+parity) %% 3329 =
    (observe a (4*half*b+2*i+parity)+
     observe a (4*half*b+2*half+2*i+parity)*rs b) %% 3329 /\
  observe c (4*half*b+2*half+2*i+parity) %% 3329 =
    (observe a (4*half*b+2*i+parity)-
     observe a (4*half*b+2*half+2*i+parity)*rs b) %% 3329.
proof.
move=> Hstage Hb Hi Hd.
have H := Hstage b Hb (2*i+parity) _; first smt().
have E0 : 2*(2*half)*b+(2*i+parity)=4*half*b+2*i+parity by ring.
have E1 : 2*(2*half)*b+2*half+(2*i+parity)=4*half*b+2*half+2*i+parity by ring.
by move: H; rewrite E0 E1.
qed.

lemma stage_component (a c:BArray512.t) (half count k parity gamma:int) (rs:int -> int) :
  0<half => 4*half*count=256 => 0<=k<128 => 0<=parity<2 =>
  coefficient_stage a c (2*half) count rs =>
  gamma^half %% 3329 =
    (if (k %/ half) %% 2=0 then rs (k %/ (2*half))
     else -rs (k %/ (2*half))) %% 3329 =>
  component_eval (observe c) (2*half*(k %/ half)) half parity gamma %% 3329 =
    component_eval (observe a) (4*half*(k %/ (2*half))) (2*half) parity gamma %% 3329.
proof.
move=> Hh Hn Hk Hd Hstage Hroot.
have [Hb [Hbit Hbase]] := path_geometry half count k Hh Hn Hk.
case ((k %/ half) %% 2=0) => Hside.
+ have Hstart : 2*half*(k %/ half)=4*half*(k %/ (2*half)) by smt().
  apply (component_block_evaluation (observe a) (observe c)
    (4*half*(k %/ (2*half))) (2*half*(k %/ half)) half
    (rs (k %/ (2*half))) gamma parity 3329); first smt().
  - move=> i Hi.
    have [Hlow _] := component_pair a c half count (k %/ (2*half)) i parity rs
      Hstage Hb Hi Hd.
    rewrite Hstart Hlow.
    congr; congr; ring.
  by move: Hroot; rewrite Hside /=.
have Hstart : 2*half*(k %/ half)=4*half*(k %/ (2*half))+2*half by smt().
apply (component_block_evaluation (observe a) (observe c)
  (4*half*(k %/ (2*half))) (2*half*(k %/ half)) half
  (-rs (k %/ (2*half))) gamma parity 3329); first smt().
+ move=> i Hi.
  have [_ Hhigh] := component_pair a c half count (k %/ (2*half)) i parity rs
    Hstage Hb Hi Hd.
  rewrite Hstart Hhigh.
  congr; congr; ring.
by move: Hroot; rewrite Hside /=.
qed.
