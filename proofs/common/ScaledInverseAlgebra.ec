(* Unnormalized radix-2 inverse algebra. Source representations and bounds
   remain separate; no modulus, root table, or native program is assumed. *)
require import AllCore IntDiv Ring StdOrder.
require import PolynomialBlock Radix2ButterflyAlgebra.
import Ring.IntID IntOrder.

op scale (s:int) (a:int -> int) : int -> int = fun i => s*a i.

lemma eqmod_scale (q n s:int) (a b:int -> int) :
  eqmod q a b n => eqmod q (scale s a) (scale s b) n.
proof.
move=> H i Hi; rewrite /scale.
exact (mod_mul_eq s (a i) s (b i) q _ (H i Hi)); done.
qed.

lemma eqmod_trans (q n:int) (a b c:int -> int) :
  eqmod q a b n => eqmod q b c n => eqmod q a c n.
proof. move=> Hab Hbc i Hi; by rewrite (Hab i Hi) (Hbc i Hi). qed.

lemma scale_one (a:int -> int) : scale 1 a=a.
proof. by rewrite /scale; apply fun_ext=> i; ring. qed.

lemma scale_compose (s t:int) (a:int -> int) :
  scale s (scale t a)=scale (s*t) a.
proof. rewrite /scale; apply fun_ext=> i; ring. qed.

lemma scaled_pair_cancel (q s z iz x y u v current0 current1 result0 result1:int) :
  (z*iz) %% q = 1 %% q =>
  forward_pair q z x y u v =>
  inverse_pair q 1 iz current0 current1 result0 result1 =>
  (s*u) %% q = current0 %% q => (s*v) %% q = current1 %% q =>
  ((2*s)*x) %% q = result0 %% q /\ ((2*s)*y) %% q = result1 %% q.
proof.
move=> Hroot [Hu Hv] [Hlo Hhi] Hcu Hcv.
have Hsu := mod_mul_eq s u s (x+z*y) q _ Hu; first done.
have Hsv := mod_mul_eq s v s (x-z*y) q _ Hv; first done.
have Ecu : current0 %% q = (s*(x+z*y)) %% q by rewrite -Hcu Hsu.
have Ecv : current1 %% q = (s*(x-z*y)) %% q by rewrite -Hcv Hsv.
have Esum : s*(x+z*y)+s*(x-z*y)=(2*s)*x by ring.
have Hsum := mod_add_eq current0 current1 (s*(x+z*y)) (s*(x-z*y)) q Ecu Ecv.
rewrite Esum in Hsum.
have Hdiff := mod_sub_eq current0 current1 (s*(x+z*y)) (s*(x-z*y)) q Ecu Ecv.
have Emul : iz*(s*(x+z*y)-s*(x-z*y))=(z*iz)*((2*s)*y) by ring.
have Hmul := mod_mul_eq iz (current0-current1)
  iz (s*(x+z*y)-s*(x-z*y)) q _ Hdiff; first done.
rewrite Emul -(modzMml (z*iz) ((2*s)*y) q) Hroot modzMml /= in Hmul.
split.
+ by rewrite Hlo /= Hsum.
by rewrite Hhi Hmul.
qed.

op unit_stage_certificate (q count:int) (roots invroots:int -> int) =
  forall block, 0<=block<count => (roots block*invroots block) %% q = 1 %% q.

lemma scaled_stage_cancel (q s width count:int)
    (roots invroots a b current result:int -> int) :
  0<width => unit_stage_certificate q count roots invroots =>
  forward_stage q width count roots a b =>
  inverse_stage q 1 width count invroots current result =>
  eqmod q (scale s b) current (2*width*count) =>
  eqmod q (scale (2*s) a) result (2*width*count).
proof.
move=> Hw Hcert Hforward Hinverse Heq.
apply (coordinates_cover width count _ Hw)=> block k Hb Hk.
have [Hl Hr] := coordinate_range width count block k Hw Hb Hk.
apply (scaled_pair_cancel q s (roots block) (invroots block)
  (a (2*width*block+k)) (a (2*width*block+width+k))
  (b (2*width*block+k)) (b (2*width*block+width+k))
  (current (2*width*block+k)) (current (2*width*block+width+k))
  (result (2*width*block+k)) (result (2*width*block+width+k))).
+ exact (Hcert block Hb).
+ exact (Hforward block k Hb Hk).
+ exact (Hinverse block k Hb Hk).
+ exact (Heq (2*width*block+k) Hl).
exact (Heq (2*width*block+width+k) Hr).
qed.

(* Convert an accumulated stage scale through a final multiplication. *)
lemma scaled_normalization (q n accumulated factor final:int)
    (coeff before after:int -> int) :
  (factor*accumulated) %% q = final %% q =>
  eqmod q (scale accumulated coeff) before n =>
  eqmod q (scale factor before) after n =>
  eqmod q (scale final coeff) after n.
proof.
move=> Hfactor Hbefore Hafter i Hi.
have E : factor*(accumulated*coeff i)=(factor*accumulated)*coeff i by ring.
have Hscaled := mod_mul_eq factor (accumulated*coeff i)
  factor (before i) q _ (Hbefore i Hi); first done.
rewrite E -(modzMml (factor*accumulated) (coeff i) q) Hfactor modzMml in Hscaled.
by rewrite /scale Hscaled (Hafter i Hi).
qed.

lemma mldsa_normalization (coeff before after:int -> int) :
  eqmod 8380417 (scale 256 coeff) before 256 =>
  eqmod 8380417 (scale 16382 before) after 256 =>
  eqmod 8380417 (scale 4294967296 coeff) after 256.
proof.
apply (scaled_normalization 8380417 256 256 16382 4294967296 coeff before after).
by done.
qed.
