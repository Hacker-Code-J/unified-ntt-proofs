(* M21 H2 adapter: leaf paths. For every cubic leaf k < 288 of the
   NTRU+864 split tree, gamma_k^(m/3) = lev_m((3k) div m) modulo 3457 for every
   block size m, obtained by chaining the generated square / cube certificates. *)
require import AllCore IntDiv Ring StdOrder.
require import PolynomialBlock MixedInverse H2LeafPoints.
import Ring.IntID IntOrder.

lemma sq_step (g e c c2 : int) : (g ^ e - c) %% 3457 = 0 => (c * c - c2) %% 3457 = 0 =>
  0 <= e => (g ^ (2 * e) - c2) %% 3457 = 0.
proof.
move=> H Hc He.
have -> : g ^ (2 * e) - c2 = (g ^ e + c) * (g ^ e - c) + (c * c - c2).
+ by rewrite (_ : 2 * e = e + e) 1:#ring exprD_nneg //; ring.
by apply add0; [apply mul0 | done].
qed.

lemma cube_step (g e c c3 : int) : (g ^ e - c) %% 3457 = 0 => (c * c * c - c3) %% 3457 = 0 =>
  0 <= e => (g ^ (3 * e) - c3) %% 3457 = 0.
proof.
move=> H Hc He.
have -> : g ^ (3 * e) - c3 = (g ^ e * g ^ e + g ^ e * c + c * c) * (g ^ e - c) + (c * c * c - c3).
+ by rewrite (_ : 3 * e = e + (e + e)) 1:#ring exprD_nneg 1,2:/# exprD_nneg 1,2:/#; ring.
by apply add0; [apply mul0 | done].
qed.


lemma paths (k : int) : 0 <= k < 288 =>
  (leaf k ^ 2 - lev6 (k %/ 2)) %% 3457 = 0 /\
  (leaf k ^ 4 - lev12 (k %/ 4)) %% 3457 = 0 /\
  (leaf k ^ 8 - lev24 (k %/ 8)) %% 3457 = 0 /\
  (leaf k ^ 16 - lev48 (k %/ 16)) %% 3457 = 0 /\
  (leaf k ^ 48 - lev144 (k %/ 48)) %% 3457 = 0 /\
  (leaf k ^ 144 - lev432 (k %/ 144)) %% 3457 = 0.
proof.
move=> Hk.
have R2 : 0 <= k %/ 2 < 144 by smt(divz_ge0 ltz_divLR).
have R4 : 0 <= k %/ 4 < 72 by smt(divz_ge0 ltz_divLR).
have R8 : 0 <= k %/ 8 < 36 by smt(divz_ge0 ltz_divLR).
have R16 : 0 <= k %/ 16 < 18 by smt(divz_ge0 ltz_divLR).
have R48 : 0 <= k %/ 48 < 6 by smt(divz_ge0 ltz_divLR).
have P1 : (leaf k ^ 1 - lev3 k) %% 3457 = 0 by rewrite expr1 /leaf.
have P2 := sq_step (leaf k) 1 (lev3 k) (lev6 (k %/ 2)) P1 _ _; [by have := sq3 k Hk | done |].
have P4 := sq_step (leaf k) 2 (lev6 (k %/ 2)) (lev12 (k %/ 4)) P2 _ _; [|done|].
+ by have := sq6 (k %/ 2) R2; [rewrite (_ : k %/ 2 %/ 2 = k %/ 4) 1:-(divz_mulp k 2 2) //].
have P8 := sq_step (leaf k) 4 (lev12 (k %/ 4)) (lev24 (k %/ 8)) P4 _ _; [|done|].
+ by have := sq12 (k %/ 4) R4; [rewrite (_ : k %/ 4 %/ 2 = k %/ 8) 1:-(divz_mulp k 4 2) //].
have P16 := sq_step (leaf k) 8 (lev24 (k %/ 8)) (lev48 (k %/ 16)) P8 _ _; [|done|].
+ by have := sq24 (k %/ 8) R8; [rewrite (_ : k %/ 8 %/ 2 = k %/ 16) 1:-(divz_mulp k 8 2) //].
have P48 := cube_step (leaf k) 16 (lev48 (k %/ 16)) (lev144 (k %/ 48)) P16 _ _; [|done|].
+ by have := cube48 (k %/ 16) R16; [rewrite (_ : k %/ 16 %/ 3 = k %/ 48) 1:-(divz_mulp k 16 3) //].
have P144 := cube_step (leaf k) 48 (lev144 (k %/ 48)) (lev432 (k %/ 144)) P48 _ _; [|done|].
+ by have := cube144 (k %/ 48) R48; [rewrite (_ : k %/ 48 %/ 3 = k %/ 144) 1:-(divz_mulp k 48 3) //].
by move: P2 P4 P8 P16 P48 P144 => /=.
qed.
