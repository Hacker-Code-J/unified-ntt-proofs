(* NTRU coefficient relations to uniform split-tree edges. No polynomial
   evaluation premise or whole-transform correctness lemma is used here. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord.
require import Array768 SourceTreePath.
require NTRUMixedContracts NTRUPlus768BasemulAlgebra.
require NTRUPlus768GeneratedStage1 NTRUMixedRadix3 NTRUMixedResiduePoints.
require NTRUPlus768GeneratedRadix2_64 NTRUPlus768GeneratedRadix2_32.
require NTRUPlus768GeneratedRadix2_16 NTRUMixedRadix2_8 NTRUMixedRadix2_4.
import Ring.IntID.

op observe = NTRUMixedContracts.observe.
op root_0 (b side:int) = if side=0 then 2735 else 723.
op root_1 (b side:int) = NTRUMixedRadix3.generated_radix3_root b side.

lemma initial_edge (ap out:W16.t Array768.t) (side z:int) :
  NTRUPlus768GeneratedStage1.generated_prefix ap out 384 =>
  0<=side<2 => root_0 0 side %% 3457=z %% 3457 =>
  edge_contract 3457 2 384 0 (384*side) z (observe ap) (observe out).
proof.
move=> Hprefix Hside Hz.
have Hchoice : side=0 \/ side=1 by smt().
have Hroot : (if side=0 then 2735 else 1-2735) %% 3457=z %% 3457.
+ by move: Hz; rewrite /root_0; case Hchoice => -> /=.
apply (edge_root_congr 3457 2 384 0 (384*side)
  (if side=0 then 2735 else 1-2735) z (observe ap) (observe out) Hroot).
have E : 384*side=0+side*384 by ring.
rewrite E.
apply (linear_selected_edge 3457 384 0 2735 (1-2735) side
  (observe ap) (observe out) Hchoice).
move=> j Hj.
have [_ [_ [Hlo Hhi]]] := Hprefix j Hj.
move: Hlo Hhi.
rewrite /NTRUPlus768GeneratedStage1.generated_half
  /NTRUPlus768GeneratedStage1.generated_root
  /NTRUPlus768GeneratedStage1.generated_other_root
  /NTRUPlus768BasemulAlgebra.q /observe /NTRUMixedContracts.observe /=.
by smt(mulrC).
qed.

lemma ternary_edge (ap out:W16.t Array768.t) (b side z:int) :
  NTRUMixedRadix3.generated_radix3_relation ap out =>
  0<=b<2 => 0<=side<3 => root_1 b side %% 3457=z %% 3457 =>
  edge_contract 3457 3 128 (384*b) (384*b+128*side) z
    (observe ap) (observe out).
proof.
move=> [_ Hstage] Hb Hside Hz.
apply (edge_root_congr 3457 3 128 (384*b) (384*b+128*side)
  (root_1 b side) z (observe ap) (observe out) Hz).
apply SourceTreePath.ternary_edge.
move=> j Hj.
have H := Hstage b side j Hb Hside Hj.
move: H.
by rewrite /NTRUPlus768BasemulAlgebra.q /observe /NTRUMixedContracts.observe
  /root_1 /=.
qed.

lemma binary_stage_edge (ap out:W16.t Array768.t)
    (width count:int) (roots:int -> int) (b side z:int) :
  NTRUMixedContracts.binary_stage ap out width count roots =>
  0<=b<count => 0<=side<2 =>
  (if side=0 then roots b else -roots b) %% 3457=z %% 3457 =>
  edge_contract 3457 2 width (2*width*b) (2*width*b+width*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hchoice : side=0 \/ side=1 by smt().
apply (edge_root_congr 3457 2 width (2*width*b) (2*width*b+width*side)
  (if side=0 then roots b else -roots b) z (observe ap) (observe out) Hz).
have E : 2*width*b+width*side=2*width*b+side*width by ring.
rewrite E.
apply (binary_selected_edge 3457 width (2*width*b) (roots b) side
  (observe ap) (observe out) Hchoice).
move=> j Hj.
have [_ [_ [Hlo Hhi]]] := Hstage b Hb j Hj.
move: Hlo Hhi; rewrite /observe.
by smt(mulrC).
qed.

lemma edge_0 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUPlus768GeneratedStage1.generated_prefix ap out 384 =>
  0<=b<1 => 0<=side<2 => root_0 b side %% 3457=z %% 3457 =>
  edge_contract 3457 2 384 (2*384*b) (2*384*b+384*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Eb : b=0 by smt().
rewrite Eb /=; apply (initial_edge ap out side z Hstage Hside).
by move: Hz; rewrite Eb.
qed.

lemma edge_1 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUMixedRadix3.generated_radix3_relation ap out =>
  0<=b<2 => 0<=side<3 => root_1 b side %% 3457=z %% 3457 =>
  edge_contract 3457 3 128 (3*128*b) (3*128*b+128*side) z
    (observe ap) (observe out).
proof. exact (ternary_edge ap out b side z). qed.

op root_2 (b side:int) =
  if side=0 then nth 0 NTRUPlus768GeneratedRadix2_64.generated_roots b
  else -(nth 0 NTRUPlus768GeneratedRadix2_64.generated_roots b).

lemma edge_2 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUPlus768GeneratedRadix2_64.generated_stage ap out =>
  0<=b<6 => 0<=side<2 => root_2 b side %% 3457=z %% 3457 =>
  edge_contract 3457 2 64 (2*64*b) (2*64*b+64*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
apply (binary_stage_edge ap out 64 6
  NTRUMixedResiduePoints.binary_root_64 b side z
  (NTRUMixedContracts.stage64_contract ap out Hstage) Hb Hside).
by move: Hz; rewrite /root_2 /NTRUPlus768GeneratedRadix2_64.generated_roots
  /NTRUMixedResiduePoints.binary_root_64 /NTRUMixedResiduePoints.binary_roots_64.
qed.

op root_3 (b side:int) =
  if side=0 then nth 0 NTRUPlus768GeneratedRadix2_32.generated_roots b
  else -(nth 0 NTRUPlus768GeneratedRadix2_32.generated_roots b).

lemma edge_3 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUPlus768GeneratedRadix2_32.generated_stage ap out =>
  0<=b<12 => 0<=side<2 => root_3 b side %% 3457=z %% 3457 =>
  edge_contract 3457 2 32 (2*32*b) (2*32*b+32*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
apply (binary_stage_edge ap out 32 12
  NTRUMixedResiduePoints.binary_root_32 b side z
  (NTRUMixedContracts.stage32_contract ap out Hstage) Hb Hside).
by move: Hz; rewrite /root_3 /NTRUPlus768GeneratedRadix2_32.generated_roots
  /NTRUMixedResiduePoints.binary_root_32 /NTRUMixedResiduePoints.binary_roots_32.
qed.

op root_4 (b side:int) =
  if side=0 then nth 0 NTRUPlus768GeneratedRadix2_16.generated_roots b
  else -(nth 0 NTRUPlus768GeneratedRadix2_16.generated_roots b).

lemma edge_4 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUPlus768GeneratedRadix2_16.generated_stage ap out =>
  0<=b<24 => 0<=side<2 => root_4 b side %% 3457=z %% 3457 =>
  edge_contract 3457 2 16 (2*16*b) (2*16*b+16*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
apply (binary_stage_edge ap out 16 24
  NTRUMixedResiduePoints.binary_root_16 b side z
  (NTRUMixedContracts.stage16_contract ap out Hstage) Hb Hside).
by move: Hz; rewrite /root_4 /NTRUPlus768GeneratedRadix2_16.generated_roots
  /NTRUMixedResiduePoints.binary_root_16 /NTRUMixedResiduePoints.binary_roots_16.
qed.

op root_5 (b side:int) =
  if side=0 then nth 0 NTRUMixedRadix2_8.generated_roots b
  else -(nth 0 NTRUMixedRadix2_8.generated_roots b).

lemma edge_5 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUMixedRadix2_8.generated_stage ap out =>
  0<=b<48 => 0<=side<2 => root_5 b side %% 3457=z %% 3457 =>
  edge_contract 3457 2 8 (2*8*b) (2*8*b+8*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
apply (binary_stage_edge ap out 8 48
  NTRUMixedResiduePoints.binary_root_8 b side z
  (NTRUMixedContracts.stage8_contract ap out Hstage) Hb Hside).
by move: Hz; rewrite /root_5 /NTRUMixedRadix2_8.generated_roots
  /NTRUMixedResiduePoints.binary_root_8 /NTRUMixedResiduePoints.binary_roots_8.
qed.

op root_6 (b side:int) =
  if side=0 then nth 0 NTRUMixedRadix2_4.generated_roots b
  else -(nth 0 NTRUMixedRadix2_4.generated_roots b).

lemma edge_6 (ap out:W16.t Array768.t) (b side z:int) :
  NTRUMixedRadix2_4.generated_stage ap out =>
  0<=b<96 => 0<=side<2 => root_6 b side %% 3457=z %% 3457 =>
  edge_contract 3457 2 4 (2*4*b) (2*4*b+4*side) z
    (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
apply (binary_stage_edge ap out 4 96
  NTRUMixedResiduePoints.binary_root_4 b side z
  (NTRUMixedContracts.stage4_contract ap out Hstage) Hb Hside).
by move: Hz; rewrite /root_6 /NTRUMixedRadix2_4.generated_roots
  /NTRUMixedResiduePoints.binary_root_4 /NTRUMixedResiduePoints.binary_roots_4.
qed.
