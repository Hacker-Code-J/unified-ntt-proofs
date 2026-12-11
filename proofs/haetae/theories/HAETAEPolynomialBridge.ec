(* A representation adapter from the shared stage relation to polynomial values. *)
require import AllCore IntDiv Ring.
require import BArray1024 HAETAELayer PolynomialBlock.

op coefficient_stage (a c:BArray1024.t) (width count:int) (rs:int -> int) =
  forall b, 0 <= b < count => forall i, 0 <= i < width =>
    observe c (2*width*b+i) %% 64513 =
      (observe a (2*width*b+i) + observe a (2*width*b+width+i)*rs b) %% 64513 /\
    observe c (2*width*b+width+i) %% 64513 =
      (observe a (2*width*b+i) - observe a (2*width*b+width+i)*rs b) %% 64513.

lemma path_geometry (width count k:int) :
  0 < width => 2*width*count=256 => 0 <= k < 256 =>
  0 <= k %/ (2*width) < count /\
  0 <= (k %/ width) %% 2 < 2 /\
  width*(k %/ width) =
    2*width*(k %/ (2*width)) + width*((k %/ width) %% 2).
proof.
move=> Hw Hn Hk.
have Hpos : 0 < 2*width by smt().
have Hlo : 0 <= k %/ (2*width) by rewrite divz_ge0 //; smt().
have Hhi : k %/ (2*width) < count.
+ rewrite ltz_divLR //; smt().
have Hmod : 0 <= (k %/ width) %% 2 < 2
  by smt(modz_ge0 ltz_pmod).
have Hdiv : k %/ (2*width) = (k %/ width) %/ 2.
+ rewrite (_ : 2*width=width*2) 1:/# divz_mulp; smt().
have Heq := divz_eq (k %/ width) 2.
split; first smt().
split; first exact Hmod.
rewrite Hdiv.
rewrite {1}Heq.
ring.
qed.

lemma stage_evaluation (a c:BArray1024.t) (width count k x:int) (rs:int -> int) :
  0 < width => 2*width*count=256 => 0 <= k < 256 =>
  coefficient_stage a c width count rs =>
  x^width %% 64513 =
    (if (k %/ width) %% 2=0 then rs (k %/ (2*width))
     else -rs (k %/ (2*width))) %% 64513 =>
  eval (observe c) (width*(k %/ width)) width x %% 64513 =
  eval (observe a) (2*width*(k %/ (2*width))) (2*width) x %% 64513.
proof.
move=> Hw Hn Hk Hstage Hroot.
have [Hb [Hd Hbase]] := path_geometry width count k Hw Hn Hk.
case ((k %/ width) %% 2=0) => Hside.
+ have Hstart : width*(k %/ width)=2*width*(k %/ (2*width)) by smt().
  apply (block_evaluation (observe a) (observe c)
    (2*width*(k %/ (2*width))) (width*(k %/ width)) width
    (rs (k %/ (2*width))) x 64513); first smt().
  - move=> i Hi.
    have [Hlow _] := Hstage (k %/ (2*width)) Hb i Hi.
    rewrite Hstart Hlow.
    have E : observe a (2*width*(k %/ (2*width))+width+i)*rs (k %/ (2*width)) =
      rs (k %/ (2*width))*observe a (2*width*(k %/ (2*width))+width+i) by ring.
    by rewrite E.
  by move: Hroot; rewrite Hside /=.
have Hstart : width*(k %/ width)=2*width*(k %/ (2*width))+width by smt().
apply (block_evaluation (observe a) (observe c)
  (2*width*(k %/ (2*width))) (width*(k %/ width)) width
  (-rs (k %/ (2*width))) x 64513); first smt().
+ move=> i Hi.
  have [_ Hhigh] := Hstage (k %/ (2*width)) Hb i Hi.
  rewrite Hstart Hhigh.
  congr; congr; ring.
by move: Hroot; rewrite Hside /=.
qed.
