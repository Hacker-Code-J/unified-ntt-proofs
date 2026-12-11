require import AllCore IntDiv Ring StdOrder.
import IntOrder Ring.IntID.

(* Only representation parameters are abstract. Every execution, arithmetic,
   and frame fact used by the rules below is an explicit lemma premise. *)
abstract theory InverseBuffer.
type buffer.
op observe : buffer -> int -> int.
op n : int.
op q : int.
op half : int.
op bounded : int -> bool.

op pair (ap rp : buffer) (base width k root : int) : bool =
  bounded (observe rp (base + k)) /\
  bounded (observe rp (base + width + k)) /\
  observe rp (base + k) %% q =
    ((observe ap (base + k) + observe ap (base + width + k)) * half) %% q /\
  observe rp (base + width + k) %% q =
    ((observe ap (base + k) - observe ap (base + width + k)) * root) %% q.

op prefix (ap rp : buffer) (base width upto root : int) : bool =
  forall k, 0 <= k < upto => pair ap rp base width k root.

op frame_except (before after : buffer) (left right : int) : bool =
  forall j, 0 <= j < n => j <> left => j <> right =>
    observe after j = observe before j.

op untouched (ap rp : buffer) (base width upto : int) : bool =
  forall j, 0 <= j < n =>
    !(base <= j < base + upto) =>
    !(base + width <= j < base + width + upto) =>
    observe rp j = observe ap j.

op pair_progress (ap rp : buffer) (base width upto root : int) : bool =
  prefix ap rp base width upto root /\ untouched ap rp base width upto.

op block_frame (before after : buffer) (base width : int) : bool =
  forall j, 0 <= j < n => j < base \/ base + 2 * width <= j =>
    observe after j = observe before j.

op stage_progress (ap rp : buffer) (width upto : int) (roots : int -> int) : bool =
  (forall b, 0 <= b < upto => prefix ap rp (2 * width * b) width width (roots b)) /\
  (forall j, 2 * width * upto <= j < n => observe rp j = observe ap j).

op stage (ap rp : buffer) (width count : int) (roots : int -> int) : bool =
  forall b, 0 <= b < count => prefix ap rp (2 * width * b) width width (roots b).

lemma pair_input_eq (a b r : buffer) (base width k root : int) :
  observe a (base + k) = observe b (base + k) =>
  observe a (base + width + k) = observe b (base + width + k) =>
  pair b r base width k root => pair a r base width k root.
proof. by move=> E0 E1; rewrite /pair E0 E1. qed.

lemma pair_output_eq (a r s : buffer) (base width k root : int) :
  observe s (base + k) = observe r (base + k) =>
  observe s (base + width + k) = observe r (base + width + k) =>
  pair a r base width k root => pair a s base width k root.
proof. by move=> E0 E1; rewrite /pair E0 E1. qed.

lemma prefix_zero (ap rp : buffer) (base width root : int) :
  prefix ap rp base width 0 root.
proof. by move=> k; rewrite lerNgt; case (k < 0). qed.

lemma pair_progress_zero (ap : buffer) (base width root : int) :
  pair_progress ap ap base width 0 root.
proof. rewrite /pair_progress; split; first apply prefix_zero.
by move=> j Hj Hlo Hhi. qed.

lemma prefix_extend (ap before after : buffer) (base width upto root : int) :
  0 <= base => 0 <= upto < width => base + 2 * width <= n =>
  prefix ap before base width upto root =>
  pair ap after base width upto root =>
  frame_except before after (base + upto) (base + width + upto) =>
  prefix ap after base width (upto + 1) root.
proof.
move=> Hb [Hu0 Huw] Hn Hprefix Hpair Hframe k [Hk0 Hku1].
case (k = upto) => [-> | Hneq]; first exact Hpair.
have Hku : k < upto by rewrite ltr_neqAle Hneq; move: Hku1; rewrite ltzS.
have Hkw : k < width by exact (ltr_trans upto k width Hku Huw).
have Hw0 : 0 <= width by apply (ler_trans upto); [exact Hu0|by apply ltrW].
have Hlo0 : 0 <= base+k by apply addr_ge0.
have Hhi0 : 0 <= base+width+k by apply addr_ge0; first by apply addr_ge0.
have Hmid : base+k < base+width by rewrite ltr_add2l.
have Hright : base+width+k < base+2*width.
+ have -> : base+2*width = (base+width)+width by ring.
  by rewrite ltr_add2l.
have Hlohi : base+k <= base+width+k by rewrite ler_add2r ler_addl.
have Hhin : base+width+k < n by exact (ltr_le_trans (base+2*width) _ _ Hright Hn).
have Hlon : base+k < n by exact (ler_lt_trans (base+width+k) _ _ Hlohi Hhin).
have E0 := Hframe (base+k) _ _ _.
+ by split.
+ apply ltr_eqF; by rewrite ltr_add2l.
+ apply ltr_eqF; apply (ltr_le_trans (base+width)); first exact Hmid.
  by rewrite ler_addl.
have E1 := Hframe (base+width+k) _ _ _.
+ by split.
+ apply gtr_eqF; apply (ltr_le_trans (base+width)).
  - by rewrite ltr_add2l.
  by rewrite ler_addl.
+ apply ltr_eqF; by rewrite ltr_add2l.
apply (pair_output_eq ap before after base width k root E0 E1).
apply Hprefix; by split.

qed.

lemma pair_progress_step (ap before after : buffer) (base width upto root : int) :
  0 <= base => 0 <= upto < width => base + 2 * width <= n =>
  pair_progress ap before base width upto root =>
  pair before after base width upto root =>
  frame_except before after (base + upto) (base + width + upto) =>
  pair_progress ap after base width (upto + 1) root.
proof.
move=> Hb Hu Hn [Hprefix Hkeep] Hpair Hframe.
have [Hu0 Huw] := Hu.
have Hw0 : 0 <= width by apply (ler_trans upto); [exact Hu0|by apply ltrW].
have Hlo0 : 0 <= base+upto by apply addr_ge0.
have Hhi0 : 0 <= base+width+upto by apply addr_ge0; first by apply addr_ge0.
have Hmid : base+upto < base+width by rewrite ltr_add2l.
have Hright : base+width+upto < base+2*width.
+ have -> : base+2*width = (base+width)+width by ring.
  by rewrite ltr_add2l.
have Hlohi : base+upto <= base+width+upto by rewrite ler_add2r ler_addl.
have Hhin : base+width+upto < n by exact (ltr_le_trans (base+2*width) _ _ Hright Hn).
have Hlon : base+upto < n by exact (ler_lt_trans (base+width+upto) _ _ Hlohi Hhin).
have E0 := Hkeep (base+upto) _ _ _.
+ by split.
+ by rewrite ltrr.
+ by rewrite lerNgt Hmid.
have E1 := Hkeep (base+width+upto) _ _ _.
+ by split.
+ by rewrite ltrNge Hlohi.
+ by rewrite ltrr.
have Hnew : pair ap after base width upto root.
+ apply (pair_input_eq ap before after base width upto root).
  - by rewrite E0.
  - by rewrite E1.
  exact Hpair.
split; first exact (prefix_extend ap before after base width upto root
  Hb Hu Hn Hprefix Hnew Hframe).
move=> j Hj Hlo Hhi.
have Hmember : forall start, start <= start+upto < start+(upto+1).
+ move=> start; split; first by rewrite ler_addl.
  move=> _; have -> : start+(upto+1) = (start+upto)+1 by ring.
  by rewrite ltr_addl.
have E := Hframe j Hj _ _.
+ apply/negP=> Hjleft; move: Hlo; by rewrite Hjleft (Hmember base).
+ apply/negP=> Hjright; move: Hhi; by rewrite Hjright (Hmember (base+width)).
rewrite E; apply Hkeep; first exact Hj.
+ apply/negP=> Hinterval.
  have [Hstart Hend] := Hinterval.
  have Hnewmem : base <= j < base+(upto+1).
  - split; first exact Hstart.
    move=> _; apply (ltr_trans (base+upto)); first exact Hend.
    have -> : base+(upto+1) = (base+upto)+1 by ring.
    by rewrite ltr_addl.
  by move: Hlo; rewrite Hnewmem.
apply/negP=> Hinterval.
  have [Hstart Hend] := Hinterval.
have Hnewmem : base+width <= j < base+width+(upto+1).
+ split; first exact Hstart.
  move=> _; apply (ltr_trans (base+width+upto)); first exact Hend.
  have -> : base+width+(upto+1) = (base+width+upto)+1 by ring.
  by rewrite ltr_addl.
by move: Hhi; rewrite Hnewmem.

qed.

lemma progress_zero (ap : buffer) (width : int) (roots : int -> int) :
  stage_progress ap ap width 0 roots.
proof. rewrite /stage_progress; split.
+ by move=> b; rewrite lerNgt; case (b < 0).
by move=> j Hj. qed.

lemma progress_step (ap before after : buffer) (width i : int) (roots : int -> int) :
  0 < width => 0 <= i => 2 * width * (i + 1) <= n =>
  stage_progress ap before width i roots =>
  prefix before after (2 * width * i) width width (roots i) =>
  block_frame before after (2 * width * i) width =>
  stage_progress ap after width (i + 1) roots.
proof.
move=> Hw Hi Hn [Hdone Hsuffix] Hcurrent Hframe.
have Hw0 : 0 <= width by apply ltrW.
have Htwo : 0 < 2*width by apply mulr_gt0.
have Htwo0 : 0 <= 2*width by apply ltrW.
have Hbase0 : 0 <= 2*width*i by apply mulr_ge0.
have Hbasenext : 2*width*i <= 2*width*(i+1).
+ rewrite ler_pmul2l; first exact Htwo.
  by rewrite ler_addl.
have Hbasen : 2*width*i <= n by exact (ler_trans _ _ _ Hbasenext Hn).
have Hbounds : forall block k, 0 <= block => 0 <= k < width =>
  0 <= 2*width*block+k /\ 0 <= 2*width*block+width+k /\
  2*width*block <= 2*width*block+k /\
  2*width*block <= 2*width*block+width+k /\
  2*width*block+k < 2*width*(block+1) /\
  2*width*block+width+k < 2*width*(block+1).
+ move=> block k Hb0 [Hk0 Hkw].
  have Hstart : 0 <= 2*width*block by apply mulr_ge0.
  have Hlo0 : 0 <= 2*width*block+k by apply addr_ge0.
  have Hhi0 : 0 <= 2*width*block+width+k by apply addr_ge0; first by apply addr_ge0.
  have Hlo : 2*width*block <= 2*width*block+k by rewrite ler_addl.
  have Hhi : 2*width*block <= 2*width*block+width+k.
  - apply (ler_trans (2*width*block+width)); by rewrite ler_addl.
  have Hright : 2*width*block+width+k < 2*width*(block+1).
  - rewrite mulrDr mulr1.
    have -> : 2*width*block+2*width = (2*width*block+width)+width by ring.
    by rewrite ltr_add2l.
  have Hlr : 2*width*block+k <= 2*width*block+width+k by rewrite ler_add2r ler_addl.
  have Hleft : 2*width*block+k < 2*width*(block+1) by exact (ler_lt_trans _ _ _ Hlr Hright).
  split; first exact Hlo0.
  split; first exact Hhi0.
  split; first exact Hlo.
  split; first exact Hhi.
  by split.
split.
+ move=> b Hb k Hk.
  have [Hb0 Hbi1] := Hb.
  case (b = i) => Hbi.
  - rewrite Hbi.
    have [Hl0 [Hr0 [Hbl [Hbr [Hln Hrn]]]]] := Hbounds i k Hi Hk.
    have Hl : 2*width*i+k < n by exact (ltr_le_trans _ _ _ Hln Hn).
    have Hr : 2*width*i+width+k < n by exact (ltr_le_trans _ _ _ Hrn Hn).
    have E0 := Hsuffix (2*width*i+k) _; first by split.
    have E1 := Hsuffix (2*width*i+width+k) _; first by split.
    apply (pair_input_eq ap before after (2*width*i) width k (roots i)).
    + by rewrite E0.
    + by rewrite E1.
    exact (Hcurrent k Hk).
  have Hbi' : b < i by rewrite ltr_neqAle Hbi; move: Hbi1; rewrite ltzS.
  have Hold : 0 <= b < i by split.
  have Hb1i : b+1 <= i by rewrite (addrC b 1) lez_add1r.
  have Hsep : 2*width*(b+1) <= 2*width*i by rewrite ler_pmul2l.
  have [Hl0 [Hr0 [Hbl [Hbr [Hln Hrn]]]]] := Hbounds b k Hb0 Hk.
  have Hlsep : 2*width*b+k < 2*width*i by exact (ltr_le_trans _ _ _ Hln Hsep).
  have Hrsep : 2*width*b+width+k < 2*width*i by exact (ltr_le_trans _ _ _ Hrn Hsep).
  have Hl : 2*width*b+k < n by exact (ltr_le_trans _ _ _ Hlsep Hbasen).
  have Hr : 2*width*b+width+k < n by exact (ltr_le_trans _ _ _ Hrsep Hbasen).
  have E0 := Hframe (2*width*b+k) _ _; first by split.
  + by left.
  have E1 := Hframe (2*width*b+width+k) _ _; first by split.
  + by left.
  exact (pair_output_eq ap before after (2*width*b) width k (roots b)
    E0 E1 (Hdone b Hold k Hk)).
move=> j [Hjbase Hjn].
have Hj0 : 0 <= j.
+ apply (ler_trans (2*width*i)); first exact Hbase0.
  exact (ler_trans _ _ _ Hbasenext Hjbase).
have Hjold : 2*width*i <= j by exact (ler_trans _ _ _ Hbasenext Hjbase).
have E := Hframe j _ _; first by split.
+ right; have -> : 2*width*i+2*width = 2*width*(i+1) by ring.
  exact Hjbase.
rewrite E; apply Hsuffix; by split.

qed.

lemma progress_complete (ap rp : buffer) (width count : int) (roots : int -> int) :
  stage_progress ap rp width count roots => stage ap rp width count roots.
proof. by move=> [Hdone _]. qed.

end InverseBuffer.
