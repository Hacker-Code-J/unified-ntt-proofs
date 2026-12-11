(* M20 R3 adapter: constructive pure NTRU+768 forward trace over arbitrary
   integer coefficient functions (asymmetric split, radix-3, five radix-2
   layers, quartic leaves) and its stride-4 remainder meaning.
   Reused unchanged: frozen StridedRemainder (component_binary_evaluation,
   component_ternary_evaluation, component_one), Radix2ButterflyAlgebra
   (forward_apply, forward_stage), and the M11 generated integer root-path
   certificates (initial_path, ternary_path, binary_path_64..4). The two
   geometry lemmas are copied from M11 NTRUMixedQuarticBridge (pure integer
   facts) to avoid importing the W16 array layer. *)
require import AllCore IntDiv List Ring StdOrder.
require import PolynomialBlock StridedRemainder Radix2ButterflyAlgebra.
require import NTRUMixedResiduePoints NTRUMixedRootPathsInitial NTRUMixedRootPathsTernary.
require import NTRUMixedRootPaths64 NTRUMixedRootPaths32 NTRUMixedRootPaths16.
require import NTRUMixedRootPaths8 NTRUMixedRootPaths4.
import Ring.IntID IntOrder.

op split_fwd (a : int -> int) (i : int) : int =
  if i < 384 then a i + initial_root * a (i + 384)
  else a (i - 384) + initial_other_root * a i.

op tern_fwd (a : int -> int) (i : int) : int =
  let b = i %/ 384 in let s = (i %% 384) %/ 128 in let j = i %% 128 in
  a (384 * b + j) + ternary_root (3 * b + s) * a (384 * b + 128 + j) +
  (ternary_root (3 * b + s) * ternary_root (3 * b + s)) * a (384 * b + 256 + j).

op [opaque] st1 (a : int -> int) = split_fwd a.
op [opaque] st2 (a : int -> int) = tern_fwd (st1 a).
op [opaque] st3 (a : int -> int) = forward_apply 3457 64 binary_root_64 (st2 a).
op [opaque] st4 (a : int -> int) = forward_apply 3457 32 binary_root_32 (st3 a).
op [opaque] st5 (a : int -> int) = forward_apply 3457 16 binary_root_16 (st4 a).
op [opaque] st6 (a : int -> int) = forward_apply 3457 8 binary_root_8 (st5 a).
op [opaque] st7 (a : int -> int) = forward_apply 3457 4 binary_root_4 (st6 a).

lemma split_pair (a : int -> int) (i : int) : 0 <= i < 384 =>
  st1 a i = a i + initial_root * a (i + 384) /\
  st1 a (i + 384) = a i + initial_other_root * a (i + 384).
proof. by move=> Hi; rewrite /st1 /split_fwd /= ifT 1:/# ifF 1:/#. qed.

lemma tern_value (a : int -> int) (b s j : int) : 0 <= b < 2 => 0 <= s < 3 => 0 <= j < 128 =>
  st2 a (384 * b + 128 * s + j) =
    st1 a (384 * b + j) + ternary_root (3 * b + s) * st1 a (384 * b + 128 + j) +
    (ternary_root (3 * b + s) * ternary_root (3 * b + s)) * st1 a (384 * b + 256 + j).
proof.
move=> Hb Hs Hj.
have E1 : (384 * b + 128 * s + j) %/ 384 = b by smt().
have E2 : ((384 * b + 128 * s + j) %% 384) %/ 128 = s by smt().
have E3 : (384 * b + 128 * s + j) %% 128 = j by smt().
by rewrite /st2 /tern_fwd /= E1 E2 E3.
qed.

lemma stage64_forward (a : int -> int) :
  forward_stage 3457 64 6 binary_root_64 (st2 a) (st3 a).
proof. by rewrite /st3; apply forward_apply_stage. qed.

lemma stage32_forward (a : int -> int) :
  forward_stage 3457 32 12 binary_root_32 (st3 a) (st4 a).
proof. by rewrite /st4; apply forward_apply_stage. qed.

lemma stage16_forward (a : int -> int) :
  forward_stage 3457 16 24 binary_root_16 (st4 a) (st5 a).
proof. by rewrite /st5; apply forward_apply_stage. qed.

lemma stage8_forward (a : int -> int) :
  forward_stage 3457 8 48 binary_root_8 (st5 a) (st6 a).
proof. by rewrite /st6; apply forward_apply_stage. qed.

lemma stage4_forward (a : int -> int) :
  forward_stage 3457 4 96 binary_root_4 (st6 a) (st7 a).
proof. by rewrite /st7; apply forward_apply_stage. qed.

lemma ternary_geometry_int (k:int) : 0<=k<192 =>
  0<=k %/ 96<2 /\ 0<=(k %/ 32) %% 3<3 /\
  k %/ 32=3*(k %/ 96)+(k %/ 32) %% 3.
proof.
move=> Hk.
have Hb : 0<=k %/ 96<2 by smt(divz_ge0 ltz_divLR).
have Hs : 0<=(k %/ 32) %% 3<3 by smt(modz_ge0 ltz_pmod).
have Hdiv : k %/ 96=(k %/ 32) %/ 3.
+ have H := divz_mulp k 32 3 _ _; first 2 done.
  by move: H; rewrite /=.
have Heq := divz_eq (k %/ 32) 3.
split; first exact Hb.
split; first exact Hs.
smt().
qed.

lemma binary_geometry_int (half count k:int) :
  0<half => 8*half*count=768 => 0<=k<192 =>
  0<=k %/ (2*half)<count /\ 0<=(k %/ half) %% 2<2 /\
  4*half*(k %/ half)=8*half*(k %/ (2*half))+4*half*((k %/ half) %% 2).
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

lemma initial_component_int (a : int -> int) (k r : int) : 0 <= k < 192 => 0 <= r < 4 =>
  component_eval (st1 a) (384 * (k %/ 96)) 96 4 r (leaf_point k) %% 3457 =
    component_eval a 0 192 4 r (leaf_point k) %% 3457.
proof.
move=> Hk Hr.
have Hpath := initial_path k Hk.
case (k < 96) => Hside.
+ have -> : k %/ 96 = 0 by apply divz_eqP; smt().
  rewrite /=.
  apply (component_binary_evaluation a (st1 a) 0 0 96 4 initial_root (leaf_point k) r 3457); first done.
  - move=> i Hi /=.
    have [Hlo _] := split_pair a (4 * i + r) _; first smt().
    by rewrite Hlo (_ : 384 + 4 * i + r = 4 * i + r + 384) 1:#ring.
  by move: Hpath; rewrite Hside.
have -> : k %/ 96 = 1 by apply divz_eqP; smt().
rewrite /=.
apply (component_binary_evaluation a (st1 a) 0 384 96 4 initial_other_root (leaf_point k) r 3457); first done.
+ move=> i Hi /=.
  have [_ Hhi] := split_pair a (4 * i + r) _; first smt().
  by rewrite (_ : 384 + 4 * i + r = 4 * i + r + 384) 1:#ring Hhi.
by move: Hpath; rewrite Hside.
qed.

lemma ternary_component_int (a : int -> int) (k r : int) : 0 <= k < 192 => 0 <= r < 4 =>
  component_eval (st2 a) (128 * (k %/ 32)) 32 4 r (leaf_point k) %% 3457 =
    component_eval (st1 a) (384 * (k %/ 96)) 96 4 r (leaf_point k) %% 3457.
proof.
move=> Hk Hr.
have [Hb [Hs Hindex]] := ternary_geometry_int k Hk.
have Hpower := ternary_path k Hk.
apply (component_ternary_evaluation (st1 a) (st2 a)
  (384 * (k %/ 96)) (128 * (k %/ 32)) 32 4 (ternary_root (k %/ 32)) (leaf_point k) r 3457); first done.
+ move=> i Hi /=.
  have H := tern_value a (k %/ 96) ((k %/ 32) %% 3) (4 * i + r) Hb Hs _; first smt().
  have E0 : 384 * (k %/ 96) + 128 * ((k %/ 32) %% 3) + (4 * i + r) = 128 * (k %/ 32) + 4 * i + r by smt().
  move: H; rewrite E0 -Hindex => ->.
  have -> : 384 * (k %/ 96) + (4 * i + r) = 384 * (k %/ 96) + 4 * i + r by ring.
  have -> : 384 * (k %/ 96) + 128 + (4 * i + r) = 384 * (k %/ 96) + 4 * 32 + 4 * i + r by ring.
  have -> : 384 * (k %/ 96) + 256 + (4 * i + r) = 384 * (k %/ 96) + 2 * 4 * 32 + 4 * i + r by ring.
  done.
by rewrite -Hpower modz_mod.
qed.

lemma binary_component_int (a c : int -> int) (half count k r gamma : int) (roots : int -> int) :
  0 < half => 8 * half * count = 768 => 0 <= k < 192 => 0 <= r < 4 =>
  forward_stage 3457 (4 * half) count roots a c =>
  gamma^half %% 3457 =
    (if (k %/ half) %% 2 = 0 then roots (k %/ (2 * half)) else - roots (k %/ (2 * half))) %% 3457 =>
  component_eval c (4 * half * (k %/ half)) half 4 r gamma %% 3457 =
    component_eval a (8 * half * (k %/ (2 * half))) (2 * half) 4 r gamma %% 3457.
proof.
move=> Hh Hn Hk Hr Hstage Hroot.
have [Hb [Hbit Hbase]] := binary_geometry_int half count k Hh Hn Hk.
have P : forall i, 0 <= i < half =>
  c (8 * half * (k %/ (2 * half)) + 4 * i + r) %% 3457 =
    (a (8 * half * (k %/ (2 * half)) + 4 * i + r) +
     roots (k %/ (2 * half)) * a (8 * half * (k %/ (2 * half)) + 4 * half + 4 * i + r)) %% 3457 /\
  c (8 * half * (k %/ (2 * half)) + 4 * half + 4 * i + r) %% 3457 =
    (a (8 * half * (k %/ (2 * half)) + 4 * i + r) -
     roots (k %/ (2 * half)) * a (8 * half * (k %/ (2 * half)) + 4 * half + 4 * i + r)) %% 3457.
+ move=> i Hi.
  have := Hstage (k %/ (2 * half)) (4 * i + r) Hb _; first smt().
  rewrite /forward_pair.
  have -> : 2 * (4 * half) * (k %/ (2 * half)) + (4 * i + r) = 8 * half * (k %/ (2 * half)) + 4 * i + r by ring.
  have -> : 2 * (4 * half) * (k %/ (2 * half)) + 4 * half + (4 * i + r) =
            8 * half * (k %/ (2 * half)) + 4 * half + 4 * i + r by ring.
  done.
case ((k %/ half) %% 2 = 0) => Hside.
+ have Hstart : 4 * half * (k %/ half) = 8 * half * (k %/ (2 * half)) by smt().
  apply (component_binary_evaluation a c (8 * half * (k %/ (2 * half))) (4 * half * (k %/ half)) half 4
    (roots (k %/ (2 * half))) gamma r 3457); first smt().
  - move=> i Hi.
    have [Hlo _] := P i Hi.
    by rewrite Hstart Hlo.
  by move: Hroot; rewrite Hside.
have Hstart : 4 * half * (k %/ half) = 8 * half * (k %/ (2 * half)) + 4 * half by smt().
apply (component_binary_evaluation a c (8 * half * (k %/ (2 * half))) (4 * half * (k %/ half)) half 4
  (- roots (k %/ (2 * half))) gamma r 3457); first smt().
+ move=> i Hi.
  have [_ Hhi] := P i Hi.
  have Eneg : forall (x z y : int), x + (- z) * y = x - z * y by move=> x z y; ring.
  by rewrite Eneg Hstart Hhi.
by move: Hroot; rewrite Hside.
qed.

op forward (a : int -> int) = st7 a.

lemma forward_residue (a : int -> int) (k r : int) : 0 <= k < 192 => 0 <= r < 4 =>
  forward a (4 * k + r) %% 3457 = component_eval a 0 192 4 r (leaf_point k) %% 3457.
proof.
move=> Hk Hr.
have E0 := initial_component_int a k r Hk Hr.
have E1 := ternary_component_int a k r Hk Hr.
have E2 := binary_component_int (st2 a) (st3 a) 16 6 k r (leaf_point k) binary_root_64
  _ _ Hk Hr (stage64_forward a) (binary_path_64 k Hk); first 2 done.
have E3 := binary_component_int (st3 a) (st4 a) 8 12 k r (leaf_point k) binary_root_32
  _ _ Hk Hr (stage32_forward a) (binary_path_32 k Hk); first 2 done.
have E4 := binary_component_int (st4 a) (st5 a) 4 24 k r (leaf_point k) binary_root_16
  _ _ Hk Hr (stage16_forward a) (binary_path_16 k Hk); first 2 done.
have E5 := binary_component_int (st5 a) (st6 a) 2 48 k r (leaf_point k) binary_root_8
  _ _ Hk Hr (stage8_forward a) (binary_path_8 k Hk); first 2 done.
have E6 := binary_component_int (st6 a) (st7 a) 1 96 k r (leaf_point k) binary_root_4
  _ _ Hk Hr (stage4_forward a) (binary_path_4 k Hk); first 2 done.
move: E0 E1 E2 E3 E4 E5 E6.
rewrite /= StridedRemainder.component_one.
move=> T0 T1 T2 T3 T4 T5 T6.
by rewrite /forward T6 T5 T4 T3 T2 T1 T0.
qed.
