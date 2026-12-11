(* M20 R3: NTRU+768 ref inverse polynomial endpoint on r3_invntt.  The input
   holds, for every quartic leaf k < 192, the four coefficients of
   coeff mod (X^4 - leaf_point k) (M11 remainder_coefficients form); the output
   is coeff itself (total scale 2^5 * 3 * 2N = 1 mod 3457), centred.
   Frozen core used unchanged: ScaledInverseAlgebra.scaled_stage_cancel,
   Radix2ButterflyAlgebra, StridedRemainder, PolynomialBlock, InverseBufferContract.
   Core extension used: MixedInverse.ternary_cancel / split_cancel. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 R3Target PolynomialBlock StridedRemainder Radix2ButterflyAlgebra ScaledInverseAlgebra.
require import MixedInverse NTRUInverseArithmetic NTRUInverseRadix2Common.
require import NTRUInverseStage4 NTRUInverseStage8 NTRUInverseStage16 NTRUInverseStage32 NTRUInverseStage64.
require import NTRUInverseRadix3 NTRUInverseFinal NTRUInverseFull NTRUInverseRootBridge.
require import NTRUMixedResiduePoints.
require NTRUVirtualForward.
import Ring.IntID IntOrder.

op input_residues (ap : BArray1536.t) (coeff : int -> int) =
  forall k r, 0 <= k < 192 => 0 <= r < 4 =>
    observe ap (4 * k + r) %% 3457 = component_eval coeff 0 192 4 r (leaf_point k) %% 3457.

op coefficient_result (coeff : int -> int) (out : BArray1536.t) =
  forall i, 0 <= i < 768 => -3457 <= observe out i < 3457 /\ observe out i %% 3457 = coeff i %% 3457.

lemma stage4_integer (a b : BArray1536.t) :
  Shared.stage a b 4 96 roots4 =>
  inverse_stage 3457 1 4 96 roots4 (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma stage8_integer (a b : BArray1536.t) :
  Shared.stage a b 8 48 roots8 =>
  inverse_stage 3457 1 8 48 roots8 (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma stage16_integer (a b : BArray1536.t) :
  Shared.stage a b 16 24 roots16 =>
  inverse_stage 3457 1 16 24 roots16 (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma stage32_integer (a b : BArray1536.t) :
  Shared.stage a b 32 12 roots32 =>
  inverse_stage 3457 1 32 12 roots32 (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma stage64_integer (a b : BArray1536.t) :
  Shared.stage a b 64 6 roots64 =>
  inverse_stage 3457 1 64 6 roots64 (observe a) (observe b).
proof.
move=> H block k Hb Hk.
have [_ [_ [Hl Hr]]] := H block Hb k Hk.
rewrite /inverse_pair /=; split; first by rewrite Hl.
by rewrite Hr mulrC.
qed.

lemma decode_values :
  decode omega_w = 2734 /\ decode y4w = 2333 /\ decode y5w = 1571 /\
  decode y2w = 1886 /\ decode y3w = 3200 /\
  decode kw = 1634 /\ decode nw = 3439 /\ decode n2w = 3421.
proof.
by rewrite /decode /omega_w /y4w /y5w /y2w /y3w /kw /nw /n2w !W16.of_sintK /W16.smod.
qed.

lemma eval_tfwd (q z1 z2 w p0 p1 p2 x0 x1 x2 : int) :
  (p0 - z1) %% q = 0 => (p0 * p0 - z2) %% q = 0 =>
  (p1 - w * z1) %% q = 0 => (p1 * p1 + z2 + w * z2) %% q = 0 =>
  (p2 + z1 + w * z1) %% q = 0 => (p2 * p2 - w * z2) %% q = 0 =>
  tfwd q z1 z2 w x0 x1 x2
    (x0 + p0 * x1 + (p0 * p0) * x2) (x0 + p1 * x1 + (p1 * p1) * x2) (x0 + p2 * x1 + (p2 * p2) * x2).
proof.
move=> A0 A1 B0 B1 C0 C1.
split.
+ apply back.
  have -> : x0 + p0 * x1 + (p0 * p0) * x2 - (x0 + z1 * x1 + z2 * x2) =
            x1 * (p0 - z1) + x2 * (p0 * p0 - z2) by ring.
  by apply add0; apply mul0.
split.
+ apply back.
  have -> : x0 + p1 * x1 + (p1 * p1) * x2 - (x0 - z2 * x2 + w * (z1 * x1 - z2 * x2)) =
            x1 * (p1 - w * z1) + x2 * (p1 * p1 + z2 + w * z2) by ring.
  by apply add0; apply mul0.
apply back.
have -> : x0 + p2 * x1 + (p2 * p2) * x2 - (x0 - z1 * x1 - w * (z1 * x1 - z2 * x2)) =
          x1 * (p2 + z1 + w * z1) + x2 * (p2 * p2 - w * z2) by ring.
by apply add0; apply mul0.
qed.

lemma tern_block (coeff : int -> int) (a5 a6 : BArray1536.t) (b i : int) (y1 y2 : W16.t) (z1 z2 : int) :
  0 <= b < 2 => 0 <= i < 128 =>
  (1 + decode omega_w + decode omega_w * decode omega_w) %% 3457 = 0 =>
  (decode y1 * decode omega_w * decode omega_w * z1 - 1) %% 3457 = 0 =>
  (decode y2 * decode omega_w * z2 - 1) %% 3457 = 0 =>
  (ternary_root (3 * b) - z1) %% 3457 = 0 =>
  (ternary_root (3 * b) * ternary_root (3 * b) - z2) %% 3457 = 0 =>
  (ternary_root (3 * b + 1) - decode omega_w * z1) %% 3457 = 0 =>
  (ternary_root (3 * b + 1) * ternary_root (3 * b + 1) + z2 + decode omega_w * z2) %% 3457 = 0 =>
  (ternary_root (3 * b + 2) + z1 + decode omega_w * z1) %% 3457 = 0 =>
  (ternary_root (3 * b + 2) * ternary_root (3 * b + 2) - decode omega_w * z2) %% 3457 = 0 =>
  eqmod 3457 (scale 32 (NTRUVirtualForward.st2 coeff)) (observe a5) 768 =>
  tern_ok a5 a6 (384 * b) y1 y2 i =>
  forall s, 0 <= s < 3 =>
    observe a6 (384 * b + 128 * s + i) %% 3457 =
      (96 * NTRUVirtualForward.st1 coeff (384 * b + 128 * s + i)) %% 3457.
proof.
move=> Hb Hi HP HY1 HY2 R0 R1 R2 R3 R4 R5 Heq Hok.
move: Hok; rewrite /tern_ok => [#] _ _ _ _ _ _ Hinv.
have U : forall s, 0 <= s < 3 => NTRUVirtualForward.st2 coeff (384 * b + 128 * s + i) =
    NTRUVirtualForward.st1 coeff (384 * b + i) +
    ternary_root (3 * b + s) * NTRUVirtualForward.st1 coeff (384 * b + 128 + i) +
    (ternary_root (3 * b + s) * ternary_root (3 * b + s)) * NTRUVirtualForward.st1 coeff (384 * b + 256 + i).
+ by move=> s Hs; exact (NTRUVirtualForward.tern_value coeff b s i Hb Hs Hi).
have Hf := eval_tfwd 3457 z1 z2 (decode omega_w)
  (ternary_root (3 * b)) (ternary_root (3 * b + 1)) (ternary_root (3 * b + 2))
  (NTRUVirtualForward.st1 coeff (384 * b + i))
  (NTRUVirtualForward.st1 coeff (384 * b + 128 + i))
  (NTRUVirtualForward.st1 coeff (384 * b + 256 + i)) R0 R1 R2 R3 R4 R5.
have E0 := Heq (384 * b + i) _; first smt().
have E1 := Heq (384 * b + i + 128) _; first smt().
have E2 := Heq (384 * b + i + 256) _; first smt().
move: E0 E1 E2; rewrite /scale /=.
have Ui0 := U 0 _; first done.
have Ui1 := U 1 _; first done.
have Ui2 := U 2 _; first done.
move: Ui0 Ui1 Ui2.
rewrite (_ : 384 * b + 128 * 0 + i = 384 * b + i) 1:#ring.
rewrite (_ : 384 * b + 128 * 1 + i = 384 * b + i + 128) 1:#ring.
rewrite (_ : 384 * b + 128 * 2 + i = 384 * b + i + 256) 1:#ring.
rewrite (_ : 3 * b + 0 = 3 * b) 1:#ring.
move=> -> -> -> E0 E1 E2.
have [T0 [T1 T2]] := ternary_cancel 3457 z1 z2 (decode omega_w) (decode y1) (decode y2) 32
  (NTRUVirtualForward.st1 coeff (384 * b + i))
  (NTRUVirtualForward.st1 coeff (384 * b + 128 + i))
  (NTRUVirtualForward.st1 coeff (384 * b + 256 + i))
  _ _ _
  (observe a5 (384 * b + i)) (observe a5 (384 * b + i + 128)) (observe a5 (384 * b + i + 256))
  (observe a6 (384 * b + i)) (observe a6 (384 * b + i + 128)) (observe a6 (384 * b + i + 256))
  HP HY1 HY2 Hf _ _ _ Hinv.
+ by rewrite -E0.
+ by rewrite -E1.
+ by rewrite -E2.
move=> s Hs.
case (s = 0) => S0.
+ rewrite S0 (_ : 384 * b + 128 * 0 + i = 384 * b + i) 1:#ring T0.
  by rewrite (_ : 3 * 32 = 96).
case (s = 1) => S1.
+ rewrite S1 (_ : 384 * b + 128 * 1 + i = 384 * b + i + 128) 1:#ring T1.
  by rewrite (_ : 384 * b + i + 128 = 384 * b + 128 + i) 1:#ring (_ : 3 * 32 = 96).
have -> : s = 2 by smt().
rewrite (_ : 384 * b + 128 * 2 + i = 384 * b + i + 256) 1:#ring T2.
by rewrite (_ : 384 * b + i + 256 = 384 * b + 256 + i) 1:#ring (_ : 3 * 32 = 96).
qed.

lemma ternary_eqmod (coeff : int -> int) (a5 a6 : BArray1536.t) :
  tern_post a5 a6 =>
  eqmod 3457 (scale 32 (NTRUVirtualForward.st2 coeff)) (observe a5) 768 =>
  eqmod 3457 (scale 96 (NTRUVirtualForward.st1 coeff)) (observe a6) 768.
proof.
move=> [P0 P1] Heq j Hj.
have [D0 [D1 [D2 [D3 [D4 _]]]]] := decode_values.
case (j < 384) => Hlt.
  have H := tern_block coeff a5 a6 0 (j %% 128) y4w y5w 1886 3200 _ _ _ _ _ _ _ _ _ _ _ Heq _;
    first 2 smt().
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by have := P0 (j %% 128) _; [smt() | rewrite /=].
  have := H ((j %% 384) %/ 128) _; first smt().
  have -> : 384 * 0 + 128 * ((j %% 384) %/ 128) + j %% 128 = j by smt().
  by move=> H'; rewrite /scale H'.
  have H := tern_block coeff a5 a6 1 (j %% 128) y2w y3w 2333 1571 _ _ _ _ _ _ _ _ _ _ _ Heq _;
    first 2 smt().
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by rewrite ?D0 ?D1 ?D2 ?D3 ?D4.
  - by have := P1 (j %% 128) _; [smt() | rewrite /=].
have := H ((j %% 384) %/ 128) _; first smt().
have -> : 384 * 1 + 128 * ((j %% 384) %/ 128) + j %% 128 = j.
+ have E1 : j %% 384 = j - 384.
  - rewrite {1}(_ : j = (j - 384) + 1 * 384) 1:#ring modzMDr modz_small //; smt().
  have E2 : j %% 128 = (j - 384) %% 128.
  - by rewrite {1}(_ : j = (j - 384) + 3 * 128) 1:#ring modzMDr.
  rewrite E1 E2; have := divz_eq (j - 384) 128; smt().
by move=> H'; rewrite /scale H'.
qed.

lemma split_eqmod (coeff : int -> int) (a6 a7 : BArray1536.t) :
  (forall k, 0 <= k < 384 => fin_ok a6 a7 k) =>
  eqmod 3457 (scale 96 (NTRUVirtualForward.st1 coeff)) (observe a6) 768 =>
  forall i, 0 <= i < 768 => observe a7 i %% 3457 = coeff i %% 3457.
proof.
move=> Hf Heq.
have [_ [_ [_ [_ [_ [D5 [D6 D7]]]]]]] := decode_values.
have Hk : forall k, 0 <= k < 384 =>
  observe a7 k %% 3457 = coeff k %% 3457 /\ observe a7 (k + 384) %% 3457 = coeff (k + 384) %% 3457.
+ move=> k Hk.
  have := Hf k Hk; rewrite /fin_ok D5 D6 D7 => [#] _ _ _ _ O0 O1.
  have [S0 S1] := NTRUVirtualForward.split_pair coeff k Hk.
  have E0 := Heq k _; first smt().
  have E1 := Heq (k + 384) _; first smt().
  move: E0 E1; rewrite /scale => E0 E1.
  have [R0 R1] := split_cancel 3457 initial_root initial_other_root 1634 3439 3421 96
    (coeff k) (coeff (k + 384))
    (NTRUVirtualForward.st1 coeff k) (NTRUVirtualForward.st1 coeff (k + 384))
    (observe a6 k) (observe a6 (k + 384)) (1634 * (observe a6 k - observe a6 (k + 384)))
    (observe a7 k) (observe a7 (k + 384)) _ _ _ _ _ _ _ O0 O1.
  - by rewrite /initial_other_root /initial_root.
  - by rewrite /initial_other_root /initial_root.
  - done.
  - by rewrite /sfwd S0 S1.
  - by rewrite E0.
  - by rewrite E1.
  - done.
  rewrite R0 R1.
  have -> : 2 * 3439 * 96 * coeff k = coeff k + (191 * coeff k) * 3457 by ring.
  have -> : 2 * 3439 * 96 * coeff (k + 384) = coeff (k + 384) + (191 * coeff (k + 384)) * 3457 by ring.
  by rewrite !modzMDr.
move=> i Hi.
case (i < 384) => Hlt; first by have [-> _] := Hk i _; [smt() | done].
have [_ H] := Hk (i - 384) _; first smt().
by move: H; rewrite (_ : i - 384 + 384 = i) 1:#ring.
qed.

lemma full_relation_polynomial (A out : BArray1536.t) (tr : BArray1536.t list) (coeff : int -> int) :
  full_relation A tr out => input_residues A coeff => coefficient_result coeff out.
proof.
move=> [_ [Hc [S0 [S1 [S2 [S3 [S4 [Ht [Hf Hout]]]]]]]]] Hres.
have H0 : eqmod 3457 (scale 1 (NTRUVirtualForward.st7 coeff)) (observe (nth witness tr 0)) 768.
+ rewrite scale_one => i Hi.
  have Hk : 0 <= i %/ 4 < 192 by smt().
  have Hr : 0 <= i %% 4 < 4 by smt().
  have E := NTRUVirtualForward.forward_residue coeff (i %/ 4) (i %% 4) Hk Hr.
  have R := Hres (i %/ 4) (i %% 4) Hk Hr.
  have Ei : 4 * (i %/ 4) + i %% 4 = i by have := divz_eq i 4; smt().
  move: E R; rewrite Ei /NTRUVirtualForward.forward => -> R.
  by rewrite Hc // R.
have H1 : eqmod 3457 (scale 2 (NTRUVirtualForward.st6 coeff)) (observe (nth witness tr 1)) 768.
+ exact (scaled_stage_cancel 3457 1 4 96 binary_root_4 roots4
    (NTRUVirtualForward.st6 coeff) (NTRUVirtualForward.st7 coeff)
    (observe (nth witness tr 0)) (observe (nth witness tr 1))
    _ cert4 (NTRUVirtualForward.stage4_forward coeff) (stage4_integer _ _ S0) H0); done.
have H2 : eqmod 3457 (scale 4 (NTRUVirtualForward.st5 coeff)) (observe (nth witness tr 2)) 768.
+ exact (scaled_stage_cancel 3457 2 8 48 binary_root_8 roots8
    (NTRUVirtualForward.st5 coeff) (NTRUVirtualForward.st6 coeff)
    (observe (nth witness tr 1)) (observe (nth witness tr 2))
    _ cert8 (NTRUVirtualForward.stage8_forward coeff) (stage8_integer _ _ S1) H1); done.
have H3 : eqmod 3457 (scale 8 (NTRUVirtualForward.st4 coeff)) (observe (nth witness tr 3)) 768.
+ exact (scaled_stage_cancel 3457 4 16 24 binary_root_16 roots16
    (NTRUVirtualForward.st4 coeff) (NTRUVirtualForward.st5 coeff)
    (observe (nth witness tr 2)) (observe (nth witness tr 3))
    _ cert16 (NTRUVirtualForward.stage16_forward coeff) (stage16_integer _ _ S2) H2); done.
have H4 : eqmod 3457 (scale 16 (NTRUVirtualForward.st3 coeff)) (observe (nth witness tr 4)) 768.
+ exact (scaled_stage_cancel 3457 8 32 12 binary_root_32 roots32
    (NTRUVirtualForward.st3 coeff) (NTRUVirtualForward.st4 coeff)
    (observe (nth witness tr 3)) (observe (nth witness tr 4))
    _ cert32 (NTRUVirtualForward.stage32_forward coeff) (stage32_integer _ _ S3) H3); done.
have H5 : eqmod 3457 (scale 32 (NTRUVirtualForward.st2 coeff)) (observe (nth witness tr 5)) 768.
+ exact (scaled_stage_cancel 3457 16 64 6 binary_root_64 roots64
    (NTRUVirtualForward.st2 coeff) (NTRUVirtualForward.st3 coeff)
    (observe (nth witness tr 4)) (observe (nth witness tr 5))
    _ cert64 (NTRUVirtualForward.stage64_forward coeff) (stage64_integer _ _ S4) H4); done.
have H6 := ternary_eqmod coeff _ _ Ht H5.
have Hfin := split_eqmod coeff _ _ Hf H6.
move=> i Hi; rewrite -Hout.
split; last exact (Hfin i Hi).
case (i < 384) => Hlt.
+ by have := Hf i _; [smt() | rewrite /fin_ok => [#] *].
have := Hf (i - 384) _; first smt().
by rewrite /fin_ok (_ : i - 384 + 384 = i) 1:#ring => [#] *.
qed.

lemma r3_invntt_polynomial_total (A : BArray1536.t) (coeff : int -> int) :
  input_bound A => input_residues A coeff =>
  phoare [R3Target.M.r3_invntt : ap = A ==> coefficient_result coeff res] = 1%r.
proof.
move=> HA Hres.
conseq (_ : _ ==> exists tr, full_relation A tr res : >= 1%r).
+ move=> &hr _ r [tr Ht].
  exact (full_relation_polynomial A r tr coeff Ht Hres).
by conseq (actual_inverse_total A HA).
qed.
