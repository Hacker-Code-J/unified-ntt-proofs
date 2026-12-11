require import AllCore IntDiv Ring StdOrder.
require import PolynomialBlock.
import IntID IntOrder.

(* Integer observations of the normal-domain radix-2 butterflies.  These
   relations contain no source-code, root-table, or canonicality assumptions. *)
op eqmod (q : int) (a b : int -> int) (n : int) =
  forall i, 0 <= i < n => a i %% q = b i %% q.

op canonical (q n : int) (a : int -> int) =
  forall i, 0 <= i < n => 0 <= a i < q.

op forward_pair (q z x y u v : int) =
  u %% q = (x + z*y) %% q /\ v %% q = (x-z*y) %% q.

op inverse_pair (q h iz u v x y : int) =
  x %% q = (h*(u+v)) %% q /\ y %% q = (iz*(u-v)) %% q.

op pair_certificate (q h z iz : int) =
  (2*h) %% q = 1 %% q /\ (2*z*iz) %% q = 1 %% q.

lemma mod_sub_eq (a b c d q : int) :
  a %% q = c %% q => b %% q = d %% q =>
  (a-b) %% q = (c-d) %% q.
proof. move=> Ha Hb; by rewrite -(modzBm a b q) -(modzBm c d q) Ha Hb. qed.

lemma forward_inverse_pair (q h z iz x y u v : int) :
  pair_certificate q h z iz => forward_pair q z x y u v =>
  inverse_pair q h iz u v x y.
proof.
move=> [Hh Hz] [Hu Hv]; split.
+ have H := mod_add_eq u v (x+z*y) (x-z*y) q Hu Hv.
  have He : h*((x+z*y)+(x-z*y)) = (2*h)*x by ring.
  have H2 := mod_mul_eq h (u+v) h ((x+z*y)+(x-z*y)) q _ H; first done.
  rewrite He -(modzMml (2*h) x q) Hh modzMml /= in H2.
  by rewrite H2.
have H := mod_sub_eq u v (x+z*y) (x-z*y) q Hu Hv.
have He : iz*((x+z*y)-(x-z*y)) = (2*z*iz)*y by ring.
have H2 := mod_mul_eq iz (u-v) iz ((x+z*y)-(x-z*y)) q _ H; first done.
rewrite He -(modzMml (2*z*iz) y q) Hz modzMml /= in H2.
by rewrite H2.
qed.

lemma inverse_forward_pair (q h z iz x y u v : int) :
  pair_certificate q h z iz => inverse_pair q h iz u v x y =>
  forward_pair q z x y u v.
proof.
move=> [Hh Hz] [Hx Hy].
have Hhalf : (z*iz) %% q = h %% q.
+ have He : (2*h)*(z*iz) = h*(2*z*iz) by ring.
  have H := mod_mul_eq (2*h) (z*iz) 1 (z*iz) q Hh _; first done.
  have H' := mod_mul_eq h (2*z*iz) h 1 q _ Hz; first done.
  move: H; rewrite He H' /= => H; by rewrite H.
have He : z*(iz*(u-v)) = (z*iz)*(u-v) by ring.
have Hzy := mod_mul_eq z y z (iz*(u-v)) q _ Hy; first done.
rewrite He -(modzMml (z*iz) (u-v) q) Hhalf modzMml in Hzy.
split.
+ have Hesum : h*(u+v)+h*(u-v) = (2*h)*u by ring.
  have H := mod_add_eq x (z*y) (h*(u+v)) (h*(u-v)) q Hx Hzy.
  rewrite Hesum -(modzMml (2*h) u q) Hh modzMml /= in H.
  by rewrite H.
have Hesub : h*(u+v)-h*(u-v) = (2*h)*v by ring.
have H := mod_sub_eq x (z*y) (h*(u+v)) (h*(u-v)) q Hx Hzy.
rewrite Hesub -(modzMml (2*h) v q) Hh modzMml /= in H.
by rewrite H.
qed.

lemma pair_inverse_equivalence (q h z iz x y u v : int) :
  pair_certificate q h z iz =>
  forward_pair q z x y u v = inverse_pair q h iz u v x y.
proof.
move=> H; rewrite eqboolP iffE; split.
+ exact (forward_inverse_pair q h z iz x y u v H).
exact (inverse_forward_pair q h z iz x y u v H).
qed.

op forward_stage (q width count : int) (roots : int -> int)
    (a b : int -> int) =
  forall block k, 0 <= block < count => 0 <= k < width =>
    forward_pair q (roots block)
      (a (2*width*block+k)) (a (2*width*block+width+k))
      (b (2*width*block+k)) (b (2*width*block+width+k)).

op inverse_stage (q half width count : int) (invroots : int -> int)
    (a b : int -> int) =
  forall block k, 0 <= block < count => 0 <= k < width =>
    inverse_pair q half (invroots block)
      (a (2*width*block+k)) (a (2*width*block+width+k))
      (b (2*width*block+k)) (b (2*width*block+width+k)).

op stage_certificate (q half count : int) (roots invroots : int -> int) =
  forall block, 0 <= block < count =>
    pair_certificate q half (roots block) (invroots block).

lemma stage_inverse_equivalence q half width count roots invroots a b :
  stage_certificate q half count roots invroots =>
  forward_stage q width count roots a b =
    inverse_stage q half width count invroots b a.
proof.
move=> Hcert; rewrite eqboolP iffE /forward_stage /inverse_stage; split.
+ move=> H block k Hb Hk.
  exact (forward_inverse_pair q half (roots block) (invroots block)
    _ _ _ _ (Hcert block Hb) (H block k Hb Hk)).
move=> H block k Hb Hk.
exact (inverse_forward_pair q half (roots block) (invroots block)
  _ _ _ _ (Hcert block Hb) (H block k Hb Hk)).
qed.

(* A constructive canonical forward layer, for the virtual trace used when
   proving convolution correctness.  Every input is defined; valid layouts
   ensure that the observed cells are exactly the intended coefficient block. *)
op forward_apply (q width : int) (roots a : int -> int) (i : int) =
  let block = i %/ (2*width) in
  let offset = i %% (2*width) in
  let base = 2*width*block in
  if offset < width then
    (a (base+offset)+roots block*a (base+width+offset)) %% q
  else
    (a (base+offset-width)-roots block*a (base+offset)) %% q.

lemma coordinate_division (width block k : int) :
  0 < width => 0 <= k < 2*width =>
  (2*width*block+k) %/ (2*width) = block /\
  (2*width*block+k) %% (2*width) = k.
proof.
move=> Hw Hk.
have Hp : 0 < 2*width by apply mulr_gt0.
have Hnz : 2*width <> 0 by apply ltr0_neq0.
have Ha : `|2*width| = 2*width by rewrite gtr0_norm.
have He : 2*width*block+k = block*(2*width)+k by ring.
have Hka : 0 <= k < `|2*width| by rewrite Ha.
split.
+ by rewrite He (divzMDl block k (2*width) Hnz) (divz_small k (2*width) Hka) /=.
by rewrite He modzMDl (modz_small k (2*width) Hka).
qed.

lemma forward_apply_pair q width roots a block k :
  0 < width => 0 <= k < width =>
  forward_pair q (roots block)
    (a (2*width*block+k)) (a (2*width*block+width+k))
    (forward_apply q width roots a (2*width*block+k))
    (forward_apply q width roots a (2*width*block+width+k)).
proof.
move=> Hw [Hk0 Hkw].
have Hw2 : width < 2*width by rewrite ltr_pmull.
have Hk2 : 0 <= k < 2*width.
+ split; first exact Hk0.
  move=> _; exact (ltr_trans width k (2*width) Hkw Hw2).
have Hwk0 : 0 <= width+k.
+ apply addr_ge0; first by apply ltrW.
  exact Hk0.
have Hwk2 : width+k < 2*width.
+ have -> : 2*width = width+width by ring.
  by rewrite ltr_add2l.
have [Hdl Hml] := coordinate_division width block k Hw Hk2.
have [Hdr Hmr] := coordinate_division width block (width+k) Hw _; first by split.
have He : 2*width*block+width+k = 2*width*block+(width+k) by ring.
rewrite /forward_pair /forward_apply /= Hdl Hml He Hdr Hmr /=.
have Hl : k < width by exact Hkw.
have Hr : !(width+k < width).
+ by rewrite -lerNgt ler_addl.
rewrite Hl Hr /= !modz_mod.
have He1 : 2*width*block+(width+k)-width = 2*width*block+k by ring.
by rewrite He1.
qed.

lemma forward_apply_stage q width count roots a :
  0 < width =>
  forward_stage q width count roots a (forward_apply q width roots a).
proof. move=> Hw block k Hb Hk; exact (forward_apply_pair q width roots a block k Hw Hk). qed.

lemma forward_apply_canonical q width roots a n :
  0 < q => canonical q n (forward_apply q width roots a).
proof.
move=> Hq i Hi; rewrite /forward_apply /=.
case (i %% (2*width)<width); move=> H; split.
+ by apply modz_ge0; apply ltr0_neq0.
+ move=> _; by apply ltz_pmod.
+ by apply modz_ge0; apply ltr0_neq0.
move=> _; by apply ltz_pmod.
qed.

lemma coordinate_range width count block k :
  0 < width => 0 <= block < count => 0 <= k < width =>
  0 <= 2*width*block+k < 2*width*count /\
  0 <= 2*width*block+width+k < 2*width*count.
proof.
move=> Hw [Hb0 Hbc] [Hk0 Hkw].
have Hwp : 0 < 2*width by apply mulr_gt0.
have Hw0 : 0 <= width by apply ltrW.
have Hbbase : 0 <= 2*width*block by apply mulr_ge0; [apply ltrW|exact Hb0].
have Hleft0 : 0 <= 2*width*block+k by apply addr_ge0.
have Hright0 : 0 <= 2*width*block+width+k by apply addr_ge0; first by apply addr_ge0.
have Hwk : width+k < 2*width.
+ have -> : 2*width = width+width by ring.
  by rewrite ltr_add2l.
have He : 2*width*block+width+k = 2*width*block+(width+k) by ring.
have Hnext : 2*width*block+width+k < 2*width*(block+1).
+ rewrite He mulrDr mulr1 ltr_add2l; exact Hwk.
have Hbc1 : block+1 <= count by rewrite (addrC block 1) lez_add1r.
have Hlast : 2*width*(block+1) <= 2*width*count by rewrite ler_pmul2l.
have Hright : 2*width*block+width+k < 2*width*count.
+ exact (ltr_le_trans _ _ _ Hnext Hlast).
have Hlr : 2*width*block+k < 2*width*block+width+k.
+ rewrite ltr_add2r ltr_addl; exact Hw.
have Hleft : 2*width*block+k < 2*width*count.
+ exact (ltr_trans _ _ _ Hlr Hright).
by split; split.
qed.

lemma coordinates_cover (width count : int) (P : int -> bool) :
  0 < width =>
  (forall block k, 0 <= block < count => 0 <= k < width =>
    P (2*width*block+k) /\ P (2*width*block+width+k)) =>
  forall i, 0 <= i < 2*width*count => P i.
proof.
move=> Hw HP i [Hi0 Hin].
have Hp : 0 < 2*width by apply mulr_gt0.
have Hnz : 2*width <> 0 by apply ltr0_neq0.
have Hb0 : 0 <= i %/ (2*width) by rewrite divz_ge0.
have Hbc : i %/ (2*width) < count.
+ rewrite ltz_divLR; first exact Hp.
  have -> : count*(2*width) = 2*width*count by ring.
  exact Hin.
have Hr0 : 0 <= i %% (2*width) by apply modz_ge0.
have Hr2 : i %% (2*width) < 2*width by apply ltz_pmod.
have Hid : i = 2*width*(i %/ (2*width))+i %% (2*width).
+ have He : 2*width*(i %/ (2*width)) = (i %/ (2*width))*(2*width) by ring.
  by rewrite He -divz_eq.
case (i %% (2*width) < width) => Hr.
+ have [H _] := HP (i %/ (2*width)) (i %% (2*width)) _ _;
    first 2 by split.
  by rewrite Hid.
have Hkw0 : 0 <= i %% (2*width)-width by rewrite subr_ge0 lerNgt Hr.
have Hkww : i %% (2*width)-width < width.
+ rewrite ltr_subl_addr.
  have -> : width+width = 2*width by ring.
  exact Hr2.
have [_ H] := HP (i %/ (2*width)) (i %% (2*width)-width) _ _;
  first 2 by split.
have He : 2*width*(i %/ (2*width))+width+(i %% (2*width)-width) = i.
+ have -> : 2*width*(i %/ (2*width))+width+(i %% (2*width)-width) =
    2*width*(i %/ (2*width))+i %% (2*width) by ring.
  by rewrite -Hid.
by move: H; rewrite He.
qed.

lemma stage_cancel q half width count roots invroots a b a' b' :
  0 < width => stage_certificate q half count roots invroots =>
  forward_stage q width count roots a b =>
  inverse_stage q half width count invroots b' a' =>
  eqmod q b b' (2*width*count) => eqmod q a a' (2*width*count).
proof.
move=> Hw Hcert Hforward Hinverse Heq.
apply (coordinates_cover width count _ Hw) => block k Hb Hk.
have [Hl Hr] := coordinate_range width count block k Hw Hb Hk.
have Hleft := Heq (2*width*block+k) Hl.
have Hright := Heq (2*width*block+width+k) Hr.
have [Ha1 Ha2] := forward_inverse_pair q half (roots block) (invroots block)
  _ _ _ _ (Hcert block Hb) (Hforward block k Hb Hk).
have [Ha1' Ha2'] := Hinverse block k Hb Hk.
have Hsum := mod_add_eq _ _ _ _ q Hleft Hright.
have Hdiff := mod_sub_eq _ _ _ _ q Hleft Hright.
have Hsum' := mod_mul_eq half _ half _ q _ Hsum; first done.
have Hdiff' := mod_mul_eq (invroots block) _ (invroots block) _ q _ Hdiff; first done.
by rewrite /= Ha1 Ha1' Ha2 Ha2' Hsum' Hdiff'.
qed.

lemma canonical_eqmod q n a b :
  0 < q => canonical q n a => canonical q n b => eqmod q a b n =>
  forall i, 0 <= i < n => a i = b i.
proof.
move=> Hq Ha Hb Heq i Hi.
have Hnorm : `|q| = q by rewrite gtr0_norm.
have Haa : 0 <= a i < `|q| by rewrite Hnorm; apply Ha.
have Hbb : 0 <= b i < `|q| by rewrite Hnorm; apply Hb.
have H := Heq i Hi.
by rewrite (modz_small (a i) q Haa) (modz_small (b i) q Hbb) in H.
qed.

lemma forward_stage_congr q width count roots a b a' b' :
  0 < width =>
  forward_stage q width count roots a b =>
  forward_stage q width count roots a' b' =>
  eqmod q a a' (2*width*count) => eqmod q b b' (2*width*count).
proof.
move=> Hw Hforward Hforward' Heq.
apply (coordinates_cover width count _ Hw) => block k Hb Hk.
have [Hl Hr] := coordinate_range width count block k Hw Hb Hk.
have Hleft := Heq (2*width*block+k) Hl.
have Hright := Heq (2*width*block+width+k) Hr.
have [Hb1 Hb2] := Hforward block k Hb Hk.
have [Hb1' Hb2'] := Hforward' block k Hb Hk.
have Hmul := mod_mul_eq (roots block) _ (roots block) _ q _ Hright; first done.
have Hsum := mod_add_eq _ _ _ _ q Hleft Hmul.
have Hdiff := mod_sub_eq _ _ _ _ q Hleft Hmul.
by rewrite /= Hb1 Hb1' Hb2 Hb2' Hsum Hdiff.
qed.

(* Both traces are indexed in forward order; an inverse execution traverses
   [reverse_trace] from index depth down to zero. *)
op forward_trace (q depth : int) (widths counts : int -> int)
    (roots : int -> int -> int) (trace : int -> int -> int) =
  forall j, 0 <= j < depth =>
    forward_stage q (widths j) (counts j) (roots j) (trace j) (trace (j+1)).

op reverse_trace (q half depth : int) (widths counts : int -> int)
    (invroots : int -> int -> int) (trace : int -> int -> int) =
  forall j, 0 <= j < depth =>
    inverse_stage q half (widths j) (counts j) (invroots j) (trace (j+1)) (trace j).

lemma range_extend i n : 0 <= i < n => 0 <= i < n+1.
proof.
move=> [Hi0 Hin]; split; first exact Hi0.
move=> _; rewrite ltzS; by apply ltrW.
qed.

lemma trace_cancel q half size depth widths counts roots invroots trace back :
  0 <= depth =>
  (forall j, 0 <= j < depth => 0 < widths j /\ 2*widths j*counts j = size) =>
  (forall j, 0 <= j < depth => stage_certificate q half (counts j) (roots j) (invroots j)) =>
  forward_trace q depth widths counts roots trace =>
  reverse_trace q half depth widths counts invroots back =>
  eqmod q (trace depth) (back depth) size => eqmod q (trace 0) (back 0) size.
proof.
elim: depth => [|depth Hd IH] Hlayout Hcert Hforward Hreverse Hend; first exact Hend.
have Hlast : 0 <= depth < depth+1 by rewrite ltzS.
have [Hw Hsize] := Hlayout depth Hlast.
have Hcancel := stage_cancel q half (widths depth) (counts depth)
  (roots depth) (invroots depth) (trace depth) (trace (depth+1))
  (back depth) (back (depth+1)) Hw (Hcert depth Hlast)
  (Hforward depth Hlast) (Hreverse depth Hlast) _.
+ by rewrite Hsize.
apply IH.
+ move=> j Hj; exact (Hlayout j (range_extend j depth Hj)).
+ move=> j Hj; exact (Hcert j (range_extend j depth Hj)).
+ move=> j Hj; exact (Hforward j (range_extend j depth Hj)).
+ move=> j Hj; exact (Hreverse j (range_extend j depth Hj)).
by rewrite Hsize in Hcancel.
qed.

lemma trace_forward_congr q size depth widths counts roots trace trace' :
  0 <= depth =>
  (forall j, 0 <= j < depth => 0 < widths j /\ 2*widths j*counts j = size) =>
  forward_trace q depth widths counts roots trace =>
  forward_trace q depth widths counts roots trace' =>
  eqmod q (trace 0) (trace' 0) size => eqmod q (trace depth) (trace' depth) size.
proof.
elim: depth => [|depth Hd IH] Hlayout Hforward Hforward' Hstart; first exact Hstart.
have Hlast : 0 <= depth < depth+1 by rewrite ltzS.
have [Hw Hsize] := Hlayout depth Hlast.
have Hprev : eqmod q (trace depth) (trace' depth) size.
+ apply IH.
  - move=> j Hj; exact (Hlayout j (range_extend j depth Hj)).
  - move=> j Hj; exact (Hforward j (range_extend j depth Hj)).
  - move=> j Hj; exact (Hforward' j (range_extend j depth Hj)).
  exact Hstart.
rewrite -Hsize.
apply (forward_stage_congr q (widths depth) (counts depth) (roots depth)
  (trace depth) (trace (depth+1)) (trace' depth) (trace' (depth+1)) Hw
  (Hforward depth Hlast) (Hforward' depth Hlast)).
by rewrite Hsize.
qed.

lemma trace_inverse_equivalence q half depth widths counts roots invroots trace :
  (forall j, 0 <= j < depth => stage_certificate q half (counts j) (roots j) (invroots j)) =>
  forward_trace q depth widths counts roots trace =
    reverse_trace q half depth widths counts invroots trace.
proof.
move=> Hcert; rewrite eqboolP iffE /forward_trace /reverse_trace; split.
+ move=> H j Hj; rewrite -(stage_inverse_equivalence q half (widths j) (counts j)
    (roots j) (invroots j) (trace j) (trace (j+1)) (Hcert j Hj)); exact (H j Hj).
move=> H j Hj; rewrite (stage_inverse_equivalence q half (widths j) (counts j)
  (roots j) (invroots j) (trace j) (trace (j+1)) (Hcert j Hj)); exact (H j Hj).
qed.

lemma radix2_butterfly_algebra_eof : true.
proof. trivial. qed.
