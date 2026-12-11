(* M21 H2: pure integer facts for the NTRU+864 product (kept apart from the
   W16/array layer). *)
require import AllCore IntDiv Ring StdBigop.
require import PolynomialBlock StridedRemainder MixedInverse TrinomialResidue3 H2LeafPoints H2LeafPaths.
import Ring.IntID Bigint.

lemma big3 (f : int -> int) : BIA.bigi predT f 0 3 = f 0 + f 1 + f 2.
proof. by rewrite (BIA.big_int_recr 2) // (BIA.big_int_recr 1) // BIA.big_int1. qed.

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

lemma cprod0 (F G : int -> int) (g : int) :
  cprod F G g 0 = comp F 0 g * comp G 0 g + g * (comp F 1 g * comp G 2 g + comp F 2 g * comp G 1 g).
proof. by rewrite /cprod big3 /=; try ring. qed.

lemma cprod1 (F G : int -> int) (g : int) :
  cprod F G g 1 = comp F 0 g * comp G 1 g + comp F 1 g * comp G 0 g + g * (comp F 2 g * comp G 2 g).
proof. by rewrite /cprod big3 /=; try ring. qed.

lemma cprod2 (F G : int -> int) (g : int) :
  cprod F G g 2 = comp F 0 g * comp G 2 g + comp F 1 g * comp G 1 g + comp F 2 g * comp G 0 g.
proof. by rewrite /cprod big3 /=; try ring. qed.

lemma congr3 (a0 a1 a2 b0 b1 b2 x0 x1 x2 y0 y1 y2 z w q : int) :
  a0 %% q = x0 %% q => a1 %% q = x1 %% q => a2 %% q = x2 %% q =>
  b0 %% q = y0 %% q => b1 %% q = y1 %% q => b2 %% q = y2 %% q => z %% q = w %% q =>
  (a0 * b0 + z * (a1 * b2 + a2 * b1)) %% q = (x0 * y0 + w * (x1 * y2 + x2 * y1)) %% q /\
  (a0 * b1 + a1 * b0 + z * (a2 * b2)) %% q = (x0 * y1 + x1 * y0 + w * (x2 * y2)) %% q /\
  (a0 * b2 + a1 * b1 + a2 * b0) %% q = (x0 * y2 + x1 * y1 + x2 * y0) %% q.
proof. by move=> *; do! (split || apply mod_add_eq || apply mod_mul_eq || assumption || done). qed.
