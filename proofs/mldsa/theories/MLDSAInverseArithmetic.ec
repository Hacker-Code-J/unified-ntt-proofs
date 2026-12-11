(* Signed arithmetic adapter for the freshly extracted inverse model.
   Generic Montgomery support and the earlier MLDSA arithmetic are imported;
   neither an inverse-transform nor a whole-product theorem is claimed here. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import MLDSARefTarget MLDSAInverseTarget MLDSAArithmetic.
import Ring.IntID IntOrder.

op decode = MLDSAArithmetic.decode.
op red = MLDSAArithmetic.SignedReductions.SREDC.

lemma reduce_equiv :
  equiv [MLDSAInverseTarget.M.__montgomery_reduce ~
         MLDSARefTarget.M.__montgomery_reduce : ={a} ==> ={res}].
proof. by sim. qed.

lemma target_reduce_exact (aint:int) :
  hoare [MLDSAInverseTarget.M.__montgomery_reduce :
    W64.to_sint a=aint ==> W32.to_sint res=red aint].
proof.
conseq reduce_equiv (MLDSAArithmetic.target_reduce_exact aint) => //.
by move=> &m H; exists a{m}; move: H=> />.
qed.

lemma target_reduce_lossless : islossless MLDSAInverseTarget.M.__montgomery_reduce.
proof. proc; islossless. qed.

lemma target_reduce_total (aint:int) :
  phoare [MLDSAInverseTarget.M.__montgomery_reduce :
    W64.to_sint a=aint ==> W32.to_sint res=red aint] = 1%r.
proof. by conseq target_reduce_lossless (target_reduce_exact aint). qed.

(* The strict lower endpoint on x excludes z=-q,x=-2^31, whose product
   reaches the reducer's excluded upper bound. Actual differences satisfy it. *)
lemma multiply_correct_wide (z:W32.t) (x:int) :
  -8380417 <= W32.to_sint z < 8380417 =>
  -2147483648 < x < 2147483648 =>
  -8380417 <= red (W32.to_sint z*x) < 8380417 /\
  red (W32.to_sint z*x) %% 8380417 = (x*decode z) %% 8380417.
proof.
move=> Hz Hx.
have Hzabs : `|W32.to_sint z| <= 8380417 by rewrite ler_norml; smt().
have Hxabs : `|x| <= 2147483647 by rewrite ler_norml; smt().
have Hprod : `|W32.to_sint z*x| <= 8380417*2147483647.
+ rewrite normrM; apply ler_pmul; smt(normr_ge0).
have Hrange : -2147483648*8380417 <= W32.to_sint z*x < 2147483648*8380417
  by move: Hprod; rewrite ler_norml; smt().
have [Hb Hc] := MLDSAArithmetic.SignedReductions.SREDCp_corr
  (W32.to_sint z*x) _ Hrange;
  first by rewrite /MLDSAArithmetic.q /MLDSAArithmetic.SignedReductions.R /=.
split; first exact Hb.
rewrite /red Hc (_ : W32.to_sint z*x*8265825=x*(W32.to_sint z*8265825)) 1:/#.
by rewrite /decode /MLDSAArithmetic.decode -modzMmr.
qed.

lemma signed_difference (bound:int) (lo hi:W32.t) :
  0<bound => 2*bound<=2147483648 =>
  -bound<=W32.to_sint lo<bound => -bound<=W32.to_sint hi<bound =>
  W32.to_sint (hi-lo)=W32.to_sint hi-W32.to_sint lo /\
  -2147483648<W32.to_sint hi-W32.to_sint lo<2147483648.
proof.
move=> Hb Hmax Hl Hh; split; last smt().
apply W32.to_sintB_small; smt().
qed.

lemma butterfly_contract (bound:int) (z lo hi t:W32.t) :
  8380417<=bound => 2*bound<=2147483648 =>
  -8380417<=W32.to_sint z<8380417 =>
  -bound<=W32.to_sint lo<bound => -bound<=W32.to_sint hi<bound =>
  W32.to_sint t=red (W32.to_sint z*(W32.to_sint hi-W32.to_sint lo)) =>
  -2*bound<=W32.to_sint (lo+hi)<2*bound /\
  -2*bound<=W32.to_sint t<2*bound /\
  W32.to_sint (lo+hi) %% 8380417 =
    (W32.to_sint lo+W32.to_sint hi) %% 8380417 /\
  W32.to_sint t %% 8380417 =
    ((W32.to_sint lo-W32.to_sint hi)*(-decode z)) %% 8380417.
proof.
move=> Hb Hmax Hz Hl Hh Ht.
have [_ Hdiff] := signed_difference bound lo hi _ Hmax Hl Hh; first smt().
have [Htbound Htc] := multiply_correct_wide z (W32.to_sint hi-W32.to_sint lo) Hz Hdiff.
have Esum : W32.to_sint (lo+hi)=W32.to_sint lo+W32.to_sint hi.
+ apply W32.to_sintD_small; smt().
rewrite Esum Ht.
split; first smt().
split; first smt().
split; first done.
rewrite Htc.
have -> : (W32.to_sint hi-W32.to_sint lo)*decode z =
    (W32.to_sint lo-W32.to_sint hi)*(-decode z) by ring.
done.
qed.

lemma final_decode : decode (W32.of_int 41978) = 16382.
proof. by rewrite /decode /MLDSAArithmetic.decode W32.of_sintK /=. qed.

lemma final_scale : (256*16382) %% 8380417 = 4294967296 %% 8380417.
proof. by done. qed.

lemma signed_final_product (x:W32.t) :
  W64.to_sint (sigextu64 x * W64.of_int 41978)=W32.to_sint x*41978.
proof.
have H := MLDSAArithmetic.signed_product x (W32.of_int 41978).
by move: H; rewrite /sigextu64 W32.of_sintK /=.
qed.

lemma final_multiply_correct (x:int) :
  -2145386752<=x<2145386752 =>
  -8380417<=red (41978*x)<8380417 /\
  red (41978*x) %% 8380417 = (x*16382) %% 8380417.
proof.
move=> Hx.
have H := multiply_correct_wide (W32.of_int 41978) x _ _.
+ by rewrite W32.of_sintK /=.
+ smt().
by move: H; rewrite W32.of_sintK final_decode /=.
qed.
