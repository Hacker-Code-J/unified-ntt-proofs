(* Pure coefficient-function evaluation preservation for one binary layer. *)
require import AllCore IntDiv Ring.
require import PolynomialBlock Radix2ButterflyAlgebra.

lemma path_geometry (width count k:int) :
  0 < width => 0 <= k < 2*width*count =>
  0 <= k %/ (2*width) < count /\
  0 <= (k %/ width) %% 2 < 2 /\
  width*(k %/ width) =
    2*width*(k %/ (2*width)) + width*((k %/ width) %% 2).
proof.
move=> Hw Hk.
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

lemma stage_evaluation (a c:int -> int) (q width count k x:int) (rs:int -> int) :
  0 < width => 0 <= k < 2*width*count =>
  forward_stage q width count rs a c =>
  x^width %% q =
    (if (k %/ width) %% 2=0 then rs (k %/ (2*width))
     else -rs (k %/ (2*width))) %% q =>
  eval c (width*(k %/ width)) width x %% q =
  eval a (2*width*(k %/ (2*width))) (2*width) x %% q.
proof.
move=> Hw Hk Hstage Hroot.
have [Hb [Hd Hbase]] := path_geometry width count k Hw Hk.
case ((k %/ width) %% 2=0) => Hside.
+ have Hstart : width*(k %/ width)=2*width*(k %/ (2*width)) by smt().
  apply (block_evaluation a c
    (2*width*(k %/ (2*width))) (width*(k %/ width)) width
    (rs (k %/ (2*width))) x q); first smt().
  - move=> i Hi.
    have [Hlow _] := Hstage (k %/ (2*width)) i Hb Hi.
    by rewrite Hstart Hlow.
  by move: Hroot; rewrite Hside /=.
have Hstart : width*(k %/ width)=2*width*(k %/ (2*width))+width by smt().
apply (block_evaluation a c
  (2*width*(k %/ (2*width))) (width*(k %/ width)) width
  (-rs (k %/ (2*width))) x q); first smt().
+ move=> i Hi.
  have [_ Hhigh] := Hstage (k %/ (2*width)) i Hb Hi.
  rewrite Hstart Hhigh.
  congr; congr; ring.
by move: Hroot; rewrite Hside /=.
qed.
