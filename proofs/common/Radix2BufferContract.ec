require import AllCore IntDiv StdOrder.

(* Only representation parameters are abstract. Every execution, arithmetic,
   and frame fact used by the rules below is an explicit lemma premise. *)
abstract theory Radix2Buffer.
type buffer.
op observe : buffer -> int -> int.
op n : int.
op q : int.
op bounded : int -> bool.

op pair (ap rp : buffer) (base width k root : int) : bool =
  bounded (observe rp (base + k)) /\
  bounded (observe rp (base + width + k)) /\
  observe rp (base + k) %% q =
    (observe ap (base + k) + observe ap (base + width + k) * root) %% q /\
  observe rp (base + width + k) %% q =
    (observe ap (base + k) - observe ap (base + width + k) * root) %% q.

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
proof. rewrite /prefix; smt(). qed.

lemma pair_progress_zero (ap : buffer) (base width root : int) :
  pair_progress ap ap base width 0 root.
proof. rewrite /pair_progress /prefix /untouched; smt(). qed.

lemma prefix_extend (ap before after : buffer) (base width upto root : int) :
  0 <= base => 0 <= upto < width => base + 2 * width <= n =>
  prefix ap before base width upto root =>
  pair ap after base width upto root =>
  frame_except before after (base + upto) (base + width + upto) =>
  prefix ap after base width (upto + 1) root.
proof.
  move=> Hb Hu Hn Hprefix Hpair Hframe k Hk.
  case (k = upto) => [-> | Hneq]; first exact Hpair.
  have Hold : 0 <= k < upto by smt().
  have E0 := Hframe (base + k) _ _ _; 1,2,3: smt().
  have E1 := Hframe (base + width + k) _ _ _; 1,2,3: smt().
  exact (pair_output_eq ap before after base width k root E0 E1 (Hprefix k Hold)).
qed.

lemma pair_progress_step (ap before after : buffer) (base width upto root : int) :
  0 <= base => 0 <= upto < width => base + 2 * width <= n =>
  pair_progress ap before base width upto root =>
  pair before after base width upto root =>
  frame_except before after (base + upto) (base + width + upto) =>
  pair_progress ap after base width (upto + 1) root.
proof.
  move=> Hb Hu Hn [Hprefix Hkeep] Hpair Hframe.
  have E0 := Hkeep (base + upto) _ _ _; 1,2,3: smt().
  have E1 := Hkeep (base + width + upto) _ _ _; 1,2,3: smt().
  have Hnew : pair ap after base width upto root.
  + apply (pair_input_eq ap before after base width upto root); smt().
  split; first exact (prefix_extend ap before after base width upto root
    Hb Hu Hn Hprefix Hnew Hframe).
  move=> j Hj Hlo Hhi.
  have E := Hframe j Hj _ _; 1,2: smt().
  rewrite E; apply Hkeep; smt().
qed.

lemma progress_zero (ap : buffer) (width : int) (roots : int -> int) :
  stage_progress ap ap width 0 roots.
proof. rewrite /stage_progress; smt(). qed.

lemma progress_step (ap before after : buffer) (width i : int) (roots : int -> int) :
  0 < width => 0 <= i => 2 * width * (i + 1) <= n =>
  stage_progress ap before width i roots =>
  prefix before after (2 * width * i) width width (roots i) =>
  block_frame before after (2 * width * i) width =>
  stage_progress ap after width (i + 1) roots.
proof.
  move=> Hw Hi Hn [Hdone Hsuffix] Hcurrent Hframe.
  split.
  + move=> b Hb k Hk.
    case (b = i) => Hbi.
    - rewrite Hbi.
      have E0 := Hsuffix (2 * width * i + k) _; first smt().
      have E1 := Hsuffix (2 * width * i + width + k) _; first smt().
      apply (pair_input_eq ap before after (2 * width * i) width k (roots i));
        smt().
    have Hold : 0 <= b < i by smt().
    have Hleft : 0 <= 2 * width * b.
    - apply IntOrder.mulr_ge0; smt().
    have Hsep : 2 * width * (b + 1) <= 2 * width * i.
    - apply IntOrder.ler_wpmul2l; smt().
    have E0 := Hframe (2 * width * b + k) _ _; 1,2: smt().
    have E1 := Hframe (2 * width * b + width + k) _ _; 1,2: smt().
    exact (pair_output_eq ap before after (2 * width * b) width k (roots b)
      E0 E1 (Hdone b Hold k Hk)).
  move=> j Hj.
  have E := Hframe j _ _; 1,2: smt().
  rewrite E; apply Hsuffix; smt().
qed.

lemma progress_complete (ap rp : buffer) (width count : int) (roots : int -> int) :
  stage_progress ap rp width count roots => stage ap rp width count roots.
proof. by move=> [Hdone _]. qed.

end Radix2Buffer.
