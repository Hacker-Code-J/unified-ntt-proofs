(* Transfer the mixed stage relations to stride-four component polynomials. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord.
require import Array768 StridedRemainder NTRUMixedContracts.
require import NTRUMixedResiduePoints NTRUMixedRootPathsInitial NTRUMixedRootPathsTernary.
require NTRUPlus768GeneratedStage1 NTRUMixedRadix3.
import Ring.IntID.

lemma initial_pair (a c:W16.t Array768.t) (i:int) :
  NTRUPlus768GeneratedStage1.generated_prefix a c 384 => 0<=i<384 =>
  observe c i %% 3457 =
    (observe a i+initial_root*observe a (i+384)) %% 3457 /\
  observe c (i+384) %% 3457 =
    (observe a i+initial_other_root*observe a (i+384)) %% 3457.
proof.
move=> Hprefix Hi.
have [_ [_ [Hlow Hhigh]]] := Hprefix i Hi.
rewrite /observe /initial_root /initial_other_root.
move: Hlow Hhigh.
rewrite /NTRUPlus768GeneratedStage1.generated_half
  /NTRUPlus768GeneratedStage1.generated_other_root
  /NTRUPlus768GeneratedStage1.generated_root /NTRUPlus768BasemulAlgebra.q.
smt(mulrC).
qed.

lemma initial_component (a c:W16.t Array768.t) (k residue:int) :
  NTRUPlus768GeneratedStage1.generated_prefix a c 384 =>
  0<=k<192 => 0<=residue<4 =>
  component_eval (observe c) (384*(k %/ 96)) 96 4 residue (leaf_point k) %% 3457 =
    component_eval (observe a) 0 192 4 residue (leaf_point k) %% 3457.
proof.
move=> Hprefix Hk Hr.
have Hpath := initial_path k Hk.
case (k<96) => Hside.
+ have Hdiv : k %/ 96=0 by apply divz_eqP; smt().
  rewrite Hdiv /=.
  apply (component_binary_evaluation (observe a) (observe c)
    0 0 96 4 initial_root (leaf_point k) residue 3457); first done.
  - move=> i Hi /=.
    have [Hlow _] := initial_pair a c (4*i+residue) Hprefix _; first smt().
    have E : 384+4*i+residue=4*i+residue+384 by ring.
    by rewrite E; exact Hlow.
  by move: Hpath; rewrite Hside /=.
have Hdiv : k %/ 96=1 by apply divz_eqP; smt().
rewrite Hdiv /=.
apply (component_binary_evaluation (observe a) (observe c)
  0 384 96 4 initial_other_root (leaf_point k) residue 3457); first done.
+ move=> i Hi /=.
  have [_ Hhigh] := initial_pair a c (4*i+residue) Hprefix _; first smt().
  have E : 384+4*i+residue=4*i+residue+384 by ring.
  by rewrite E; exact Hhigh.
by move: Hpath; rewrite Hside /=.
qed.

lemma ternary_geometry (k:int) : 0<=k<192 =>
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

lemma ternary_root_index (b s:int) :
  0<=b<2 => 0<=s<3 =>
  NTRUMixedRadix3.generated_radix3_root b s=ternary_root (3*b+s).
proof.
move=> Hb Hs.
case (b=0) => Eb.
+ rewrite Eb.
  case (s=0) => Es0.
  - rewrite Es0 /NTRUMixedRadix3.generated_radix3_root
    /NTRUMixedRadix3.generated_radix3_exp /ternary_root /ternary_roots; by simplify.
  case (s=1) => Es1.
  - rewrite Es1 /NTRUMixedRadix3.generated_radix3_root
    /NTRUMixedRadix3.generated_radix3_exp /ternary_root /ternary_roots; by simplify.
  have -> : s=2 by smt().
  rewrite /NTRUMixedRadix3.generated_radix3_root
    /NTRUMixedRadix3.generated_radix3_exp /ternary_root /ternary_roots; by simplify.
have -> : b=1 by smt().
case (s=0) => Es0.
+ rewrite Es0 /NTRUMixedRadix3.generated_radix3_root
    /NTRUMixedRadix3.generated_radix3_exp /ternary_root /ternary_roots; by simplify.
case (s=1) => Es1.
+ rewrite Es1 /NTRUMixedRadix3.generated_radix3_root
    /NTRUMixedRadix3.generated_radix3_exp /ternary_root /ternary_roots; by simplify.
have -> : s=2 by smt().
rewrite /NTRUMixedRadix3.generated_radix3_root
    /NTRUMixedRadix3.generated_radix3_exp /ternary_root /ternary_roots; by simplify.
qed.

lemma ternary_component (a c:W16.t Array768.t) (k residue:int) :
  NTRUMixedRadix3.generated_radix3_relation a c =>
  0<=k<192 => 0<=residue<4 =>
  component_eval (observe c) (128*(k %/ 32)) 32 4 residue (leaf_point k) %% 3457 =
    component_eval (observe a) (384*(k %/ 96)) 96 4 residue (leaf_point k) %% 3457.
proof.
move=> [_ Hstage] Hk Hr.
have [Hb [Hs Hindex]] := ternary_geometry k Hk.
have Hroot := ternary_root_index (k %/ 96) ((k %/ 32) %% 3) Hb Hs.
have Hpower := ternary_path k Hk.
apply (component_ternary_evaluation (observe a) (observe c)
  (384*(k %/ 96)) (128*(k %/ 32)) 32 4
  (ternary_root (k %/ 32)) (leaf_point k) residue 3457); first done.
+ move=> i Hi /=.
  have H := Hstage (k %/ 96) ((k %/ 32) %% 3) (4*i+residue)
    Hb Hs _; first smt().
  have E0 : 384*(k %/ 96)+128*((k %/ 32) %% 3)+(4*i+residue)=
    128*(k %/ 32)+4*i+residue by smt().
  have E1 : 384*(k %/ 96)+(4*i+residue)=384*(k %/ 96)+4*i+residue by ring.
  have E2 : 384*(k %/ 96)+128+(4*i+residue)=
    384*(k %/ 96)+128+4*i+residue by ring.
  have E3 : 384*(k %/ 96)+256+(4*i+residue)=
    384*(k %/ 96)+256+4*i+residue by ring.
  have R : NTRUMixedRadix3.generated_radix3_root (k %/ 96) ((k %/ 32) %% 3)=
    ternary_root (k %/ 32) by rewrite Hroot -Hindex.
  move: H; rewrite E0 E1 E2 E3 R /observe /NTRUPlus768BasemulAlgebra.q expr2.
  done.
by rewrite -Hpower modz_mod.
qed.

lemma binary_geometry (half count k:int) :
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

lemma binary_pair (a c:W16.t Array768.t)
    (half count b i residue:int) (roots:int -> int) :
  binary_stage a c (4*half) count roots =>
  0<=b<count => 0<=i<half => 0<=residue<4 =>
  observe c (8*half*b+4*i+residue) %% 3457 =
    (observe a (8*half*b+4*i+residue)+
     observe a (8*half*b+4*half+4*i+residue)*roots b) %% 3457 /\
  observe c (8*half*b+4*half+4*i+residue) %% 3457 =
    (observe a (8*half*b+4*i+residue)-
     observe a (8*half*b+4*half+4*i+residue)*roots b) %% 3457.
proof.
move=> Hstage Hb Hi Hr.
have [_ [_ H]] := Hstage b Hb (4*i+residue) _; first smt().
have E0 : 2*(4*half)*b+(4*i+residue)=8*half*b+4*i+residue by ring.
have E1 : 2*(4*half)*b+4*half+(4*i+residue)=
  8*half*b+4*half+4*i+residue by ring.
by move: H; rewrite E0 E1.
qed.

lemma binary_component (a c:W16.t Array768.t)
    (half count k residue gamma:int) (roots:int -> int) :
  0<half => 8*half*count=768 => 0<=k<192 => 0<=residue<4 =>
  binary_stage a c (4*half) count roots =>
  gamma^half %% 3457 =
    (if (k %/ half) %% 2=0 then roots (k %/ (2*half))
     else -roots (k %/ (2*half))) %% 3457 =>
  component_eval (observe c) (4*half*(k %/ half)) half 4 residue gamma %% 3457 =
    component_eval (observe a) (8*half*(k %/ (2*half))) (2*half) 4 residue gamma %% 3457.
proof.
move=> Hh Hn Hk Hr Hstage Hroot.
have [Hb [Hbit Hbase]] := binary_geometry half count k Hh Hn Hk.
case ((k %/ half) %% 2=0) => Hside.
+ have Hstart : 4*half*(k %/ half)=8*half*(k %/ (2*half)) by smt().
  apply (component_binary_evaluation (observe a) (observe c)
    (8*half*(k %/ (2*half))) (4*half*(k %/ half)) half 4
    (roots (k %/ (2*half))) gamma residue 3457); first smt().
  - move=> i Hi.
    have [Hlow _] := binary_pair a c half count (k %/ (2*half)) i residue roots
      Hstage Hb Hi Hr.
    rewrite Hstart Hlow.
    congr; congr; ring.
  by move: Hroot; rewrite Hside /=.
have Hstart : 4*half*(k %/ half)=8*half*(k %/ (2*half))+4*half by smt().
apply (component_binary_evaluation (observe a) (observe c)
  (8*half*(k %/ (2*half))) (4*half*(k %/ half)) half 4
  (-roots (k %/ (2*half))) gamma residue 3457); first smt().
+ move=> i Hi.
  have [_ Hhigh] := binary_pair a c half count (k %/ (2*half)) i residue roots
    Hstage Hb Hi Hr.
  rewrite Hstart Hhigh.
  congr; congr; ring.
by move: Hroot; rewrite Hside /=.
qed.
