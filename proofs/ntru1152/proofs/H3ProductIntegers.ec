(* M22 H3: pure integer facts for the NTRU+1152 product (kept apart from the
   W16/array layer). Quartic analogue of M21 H2ProductIntegers. *)
require import AllCore IntDiv Ring StdBigop.
require import PolynomialBlock StridedRemainder MixedInverse TrinomialResidue1152 H2LeafPoints H2LeafPaths.
import Ring.IntID Bigint.

lemma big4 (f : int -> int) : BIA.bigi predT f 0 4 = f 0 + f 1 + f 2 + f 3.
proof. by rewrite (BIA.big_int_recr 3) // (BIA.big_int_recr 2) // (BIA.big_int_recr 1) // BIA.big_int1. qed.

lemma leaf_tri (k : int) : 0 <= k < 288 => (leaf k ^ 288 - leaf k ^ 144 + 1) %% 3457 = 0.
proof.
move=> Hk.
have [_ [_ [_ [_ [_ P]]]]] := paths k Hk.
have -> : leaf k ^ 288 = leaf k ^ 144 * leaf k ^ 144 by rewrite -exprD_nneg.
pose x := leaf k ^ 144.
pose c := lev432 (k %/ 144).
have Hc : (c * c - c + 1) %% 3457 = 0.
+ have : k %/ 144 = 0 \/ k %/ 144 = 1 by smt(divz_ge0 ltz_divLR).
  by case => E; rewrite /c E /lev432 /lev432l.
have -> : x * x - x + 1 = (x + c - 1) * (x - c) + (c * c - c + 1) by ring.
by apply add0; [apply mul0 | done].
qed.

lemma qprod0 (F G : int -> int) (g : int) :
  qprod F G g 0 = comp F 0 g * comp G 0 g + g * (comp F 1 g * comp G 3 g + comp F 2 g * comp G 2 g + comp F 3 g * comp G 1 g).
proof. by rewrite /qprod big4 /=; try ring. qed.

lemma qprod1 (F G : int -> int) (g : int) :
  qprod F G g 1 = comp F 0 g * comp G 1 g + comp F 1 g * comp G 0 g + g * (comp F 2 g * comp G 3 g + comp F 3 g * comp G 2 g).
proof. by rewrite /qprod big4 /=; try ring. qed.

lemma qprod2 (F G : int -> int) (g : int) :
  qprod F G g 2 = comp F 0 g * comp G 2 g + comp F 1 g * comp G 1 g + comp F 2 g * comp G 0 g + g * (comp F 3 g * comp G 3 g).
proof. by rewrite /qprod big4 /=; try ring. qed.

lemma qprod3 (F G : int -> int) (g : int) :
  qprod F G g 3 = comp F 0 g * comp G 3 g + comp F 1 g * comp G 2 g + comp F 2 g * comp G 1 g + comp F 3 g * comp G 0 g.
proof. by rewrite /qprod big4 /=; try ring. qed.

lemma congr4 (a0 a1 a2 a3 b0 b1 b2 b3 x0 x1 x2 x3 y0 y1 y2 y3 z w q : int) :
  a0 %% q = x0 %% q => a1 %% q = x1 %% q => a2 %% q = x2 %% q => a3 %% q = x3 %% q =>
  b0 %% q = y0 %% q => b1 %% q = y1 %% q => b2 %% q = y2 %% q => b3 %% q = y3 %% q => z %% q = w %% q =>
  (a0 * b0 + z * (a1 * b3 + a2 * b2 + a3 * b1)) %% q = (x0 * y0 + w * (x1 * y3 + x2 * y2 + x3 * y1)) %% q /\
  (a0 * b1 + a1 * b0 + z * (a2 * b3 + a3 * b2)) %% q = (x0 * y1 + x1 * y0 + w * (x2 * y3 + x3 * y2)) %% q /\
  (a0 * b2 + a1 * b1 + a2 * b0 + z * (a3 * b3)) %% q = (x0 * y2 + x1 * y1 + x2 * y0 + w * (x3 * y3)) %% q /\
  (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) %% q = (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) %% q.
proof. by move=> *; do! (split || apply mod_add_eq || apply mod_mul_eq || assumption || done). qed.
