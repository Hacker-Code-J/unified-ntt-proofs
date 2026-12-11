(* Scalar 16-bit arithmetic adapter. The fixed-shift bit proofs are adapted
   from the pinned Formosa MLKEMFCLib/Fq proof patterns and checked locally;
   no legacy ML-KEM correctness or field theory is imported. *)
require import AllCore IntDiv Ring StdOrder List.
from Jasmin require import JWord JModel_x86.
require import Montgomery MLKEMRefTarget.
import Ring.IntID IntOrder.

op q : int = 3329.
lemma qE : q = 3329 by rewrite /q.

clone import SignedReductions with
  op k <- 16,
  op q <- q,
  op qinv <- 62209,
  op Rinv <- 169
  proof gt2_k by done
  proof q_bnd by (rewrite /R qE => />)
  proof q_odd1 by (rewrite qE => />)
  proof q_odd2 by (rewrite qE => />)
  proof qqinv by (rewrite /R qE => />)
  proof Rinv_gt0 by (auto => />)
  proof RRinv by (rewrite /R qE => />)
  proof qinv_bnd by (rewrite /R => />).

op decode (z:W16.t) : int = (W16.to_sint z * 169) %% 3329.

lemma smod_W16 a :
  smod a W16.modulus = W16.smod (a %% W16.modulus).
proof. by rewrite smodE /W16.smod /=. qed.

lemma smod_W32 a :
  smod a W32.modulus = W32.smod (a %% W32.modulus).
proof. by rewrite smodE /W32.smod /=. qed.

lemma signed_product (a b:W16.t) :
  W32.to_sint (sigextu32 a * sigextu32 b) = W16.to_sint a * W16.to_sint b.
proof.
have Ha := W16.to_sint_cmp a.
have Hb := W16.to_sint_cmp b.
rewrite /sigextu32 W32.of_intM W32.of_sintK -smod_W32.
apply smod_small; first done.
move: Ha Hb; simplify; smt().
qed.

lemma aux16_0 x :
  16 <= x < 32 =>
   (W32.of_int 4294901760).[x] = true.
proof.
rewrite of_intwE => />. 
rewrite /int_bit => />.
case (x = 16); first by move =>  -> />. 
move => *;case (x = 17); first by move =>  -> />. 
move => *;case (x = 18); first by move =>  -> />. 
move => *;case (x = 19); first by move =>  -> />. 
move => *;case (x = 20); first by move =>  -> />. 
move => *;case (x = 21); first by move =>  -> />. 
move => *;case (x = 22); first by move =>  -> />. 
move => *;case (x = 23); first by move =>  -> />. 
move => *;case (x = 24); first by move =>  -> />. 
move => *;case (x = 25); first by move =>  -> />. 
move => *;case (x = 26); first by move =>  -> />. 
move => *;case (x = 27); first by move =>  -> />. 
move => *;case (x = 28); first by move =>  -> />. 
move => *;case (x = 29); first by move =>  -> />. 
move => *;case (x = 30); first by move =>  -> />. 
move => *;case (x = 31); first by move =>  -> />. 
by smt().
qed.

lemma aux16_1 x :
  0 <= x < 16 =>
   (W32.of_int 4294901760).[x] = false.
proof.
rewrite of_intwE => />. 
rewrite /int_bit => />. 
case (x = 0); first by move =>  -> />. 
move => *;case (x = 1); first by move =>  -> />. 
move => *;case (x = 2); first by move =>  -> />. 
move => *;case (x = 3); first by move =>  -> />. 
move => *;case (x = 4); first by move =>  -> />. 
move => *;case (x = 5); first by move =>  -> />. 
move => *;case (x = 6); first by move =>  -> />. 
move => *;case (x = 7); first by move =>  -> />. 
move => *;case (x = 8); first by move =>  -> />. 
move => *;case (x = 9); first by move =>  -> />. 
move => *;case (x = 10); first by move =>  -> />. 
move => *;case (x = 11); first by move =>  -> />. 
move => *;case (x = 12); first by move =>  -> />. 
move => *;case (x = 13); first by move =>  -> />. 
move => *;case (x = 14); first by move =>  -> />. 
move => *;case (x = 15); first by move =>  -> />. 
by smt().
qed.

lemma aux16_2 (a : W32.t) :
  (a `>>>` 16) + (of_int 4294901760)%W32
              = (a `>>>` 16) `|` (of_int 4294901760)%W32.
proof. 
rewrite orw_xpnd.
have -> : (a `>>>` 16) `&` (of_int 4294901760)%W32 = W32.of_int 0.
+ have ? : (0 <= to_uint (a `>>>` 16) < 65536) by 
    rewrite to_uint_shr => />; smt(divz_ge0 ltz_divLR pow2_32 W32.to_uint_cmp).
  apply W32.ext_eq =>  x xbnd.
  case (0 <= x < 16); 1: by move => smallx; rewrite andwE aux16_1 => /> /#.
  move => largex; rewrite /(`>>>`) /of_int /bits2w /= /int2bs /= /mkseq /= !initiE //=. 
  rewrite !(nth_map 0 false _ x (iota_ 0 32)); 1, 2: by smt(size_iota).
  by rewrite !nth_iota //=; smt(W32.get_out).
by ring.
qed.

(* FIX ME: Generalize and move to JWord *)
lemma SAR_sem16 (a : W32.t) : a `|>>` W8.of_int 16 = W32.of_int (to_sint a %/ 2^16).
proof.
rewrite /(`|>>`) to_sintE /smod sarE.
rewrite W8.of_uintK; apply W32.ext_eq => x x_b; rewrite initiE => />.
case (2147483648 <= to_uint a); last first. (* positive numbers *)
+ move => ab; rewrite W32.of_intwE x_b /= /int_bit /=. 
  rewrite /min  /= get_to_uint /= (modz_small _ 4294967296); 1: smt(W32.to_uint_cmp).
  case (31 < x + 16). (*high bits*)
  + move => hb /=;rewrite pdiv_small; 1: by smt(W32.to_uint_cmp).
    rewrite mod0z /=.
    have -> : to_uint a %/ 65536 %/ 2 ^ x = 0; last by smt(mod0z). 
    apply  (divz_eq0 (to_uint a %/ 65536) (2^x)); 1: by smt(gt0_pow2). 
    split; 1: by smt(divz_ge0 W32.to_uint_cmp).
    have /= ? : 2^15 <= 2^x by  apply StdOrder.IntOrder.ler_weexpn2l=> // /#.
    by smt(leq_div2r).
 move => /= lb.
 have -> : to_uint a %/ 2 ^ (x + 16) = to_uint a %/ 65536 %/ 2 ^ x; last by smt().
 rewrite -pow2_16 {1}(divz_eq (to_uint a) (2^16)) exprD_nneg //=; 1: smt().
 rewrite divmod_mul;
 by smt(divmod_mul gt0_pow2). 

move => neg.
rewrite divzDr //= -pow2_16 -to_uint_shr //=.
rewrite of_intS to_uintK /W32.([-]) /ulift1  aux16_2 orwE /=.
case (31 < x + 16); last by  move => x_tub; rewrite aux16_1 /= /#.
move => x_tlb; rewrite /min x_tlb aux16_0 /=; 1: by smt().
rewrite get_to_uint => />.
by smt(W32.to_uint_cmp pow2_32).
qed.

lemma aux26_0 x :
  6 <= x < 32 => (W32.of_int 4294967232).[x] = true.
proof.
rewrite of_intwE => />. 
rewrite /int_bit => />. 
case (x = 6); first by move =>  -> />. 
move => *;case (x = 7); first by move =>  -> />. 
move => *;case (x = 8); first by move =>  -> />. 
move => *;case (x = 9); first by move =>  -> />. 
move => *;case (x = 10); first by move =>  -> />. 
move => *;case (x = 11); first by move =>  -> />. 
move => *;case (x = 12); first by move =>  -> />. 
move => *;case (x = 13); first by move =>  -> />. 
move => *;case (x = 14); first by move =>  -> />. 
move => *;case (x = 15); first by move =>  -> />. 
move => *;case (x = 16); first by move =>  -> />. 
move => *;case (x = 17); first by move =>  -> />. 
move => *;case (x = 18); first by move =>  -> />. 
move => *;case (x = 19); first by move =>  -> />. 
move => *;case (x = 20); first by move =>  -> />. 
move => *;case (x = 21); first by move =>  -> />. 
move => *;case (x = 22); first by move =>  -> />. 
move => *;case (x = 23); first by move =>  -> />. 
move => *;case (x = 24); first by move =>  -> />. 
move => *;case (x = 25); first by move =>  -> />. 
move => *;case (x = 26); first by move =>  -> />. 
move => *;case (x = 27); first by move =>  -> />. 
move => *;case (x = 28); first by move =>  -> />. 
move => *;case (x = 29); first by move =>  -> />. 
move => *;case (x = 30); first by move =>  -> />. 
move => *;case (x = 31); first by move =>  -> />. 
by smt().
qed.

lemma aux26_1 x :
  0 <= x < 6 => (W32.of_int 4294967232).[x] = false.
proof.
rewrite of_intwE => />. 
rewrite /int_bit => />. 
case (x = 0); first by move =>  -> />. 
move => *;case (x = 1); first by move =>  -> />. 
move => *;case (x = 2); first by move =>  -> />. 
move => *;case (x = 3); first by move =>  -> />. 
move => *;case (x = 4); first by move =>  -> />. 
move => *;case (x = 5); first by move =>  -> />. 
by smt().
qed.

lemma aux26_2 (a : W32.t) :
  (a `>>>` 26) + (of_int 4294967232)%W32
              = (a `>>>` 26) `|` (of_int 4294967232)%W32.
proof. 
rewrite orw_xpnd.
have -> : (a `>>>` 26) `&` (of_int 4294967232)%W32 = W32.of_int 0.
+ have ? : (0 <= to_uint (a `>>>` 26) < 64) by 
    rewrite to_uint_shr => />; smt(divz_ge0 ltz_divLR pow2_32 W32.to_uint_cmp).
  apply W32.ext_eq =>  x xbnd.
  case (0 <= x < 6); 1: by move => smallx; rewrite andwE aux26_1 => /> /#.
  move => largex; rewrite /(`>>>`) /of_int /bits2w /= /int2bs /= /mkseq /= !initiE 1..3://=. 
  rewrite !(nth_map 0 false _ x (iota_ 0 32)); 1, 2: by smt(size_iota).
  by rewrite !nth_iota 1://=; smt(W32.get_out).
by ring.
qed.

(* FIX ME: Generalize and move to JWord *)
lemma SAR_sem26 (a : W32.t) :
   a `|>>` W8.of_int 26 = W32.of_int (to_sint a %/ 2^26).
proof.
rewrite /(`|>>`) to_sintE /smod sarE.
rewrite W8.of_uintK; apply W32.ext_eq => x x_b; rewrite initiE => />.
case (2147483648 <= to_uint a); last first. (* positive numbers *)
+ move => ab; rewrite W32.of_intwE x_b /= /int_bit /=. 
  rewrite /min  /= get_to_uint /= (modz_small _ 4294967296); 1: smt(W32.to_uint_cmp).
  case (31 < x + 26). (*high bits*)
  + move => hb /=;rewrite pdiv_small; 1: by smt(W32.to_uint_cmp).
    rewrite mod0z /=.
    have -> : to_uint a %/ 67108864 %/ 2 ^ x = 0; last by smt(mod0z). 
    apply  (divz_eq0 (to_uint a %/ 67108864) (2^x)); 1: by smt(gt0_pow2). 
    split; 1: by smt(divz_ge0 W32.to_uint_cmp).
    have /= ? : 2^5 <= 2^x by  apply StdOrder.IntOrder.ler_weexpn2l => /#.
    by smt(leq_div2r).
 move => /= lb.
 have -> : to_uint a %/ 2 ^ (x + 26) = to_uint a %/ 67108864 %/ 2 ^ x; last by smt().
 rewrite (_: 67108864 = 2^26) 1:// {1}(divz_eq (to_uint a) (2^26)) exprD_nneg 2://; 1: smt().
 by rewrite divmod_mul;smt(gt0_pow2).

move => neg.
rewrite divzDr 1:// /= (_: 67108864 = 2^26) 1:// -to_uint_shr 1:// /=.
rewrite of_intS to_uintK /W32.([-]) /ulift1  aux26_2 orwE /=.
case (31 < x + 26); last by  move => x_tub; rewrite aux26_1 /= /#.
move => x_tlb; rewrite /min x_tlb aux26_0 /=; 1: by smt().
rewrite get_to_uint => />.
by smt(W32.to_uint_cmp pow2_32).
qed.



lemma multiply_correct (z:W16.t) (x:int) :
  -3329 <= W16.to_sint z < 3329 =>
  -28672 <= x <= 28672 =>
  -3329 <= SignedReductions.SREDC (W16.to_sint z*x) < 3329 /\
  SignedReductions.SREDC (W16.to_sint z*x) %% 3329 = (x*decode z) %% 3329.
proof.
move=> Hz Hx.
have Hzabs : `|W16.to_sint z| <= 3329 by rewrite ler_norml; smt().
have Hxabs : `|x| <= 28672 by rewrite ler_norml; smt().
have Hprod : `|W16.to_sint z*x| <= 3329*28672.
+ rewrite normrM; apply ler_pmul; smt(normr_ge0).
have Hrange : -32768*3329 <= W16.to_sint z*x < 32768*3329
  by move: Hprod; rewrite ler_norml; smt().
have [Hb Hc] := SignedReductions.SREDCp_corr (W16.to_sint z*x) _ Hrange;
  first by rewrite /q /SignedReductions.R /=.
split; first exact Hb.
rewrite Hc (_ : W16.to_sint z*x*169=x*(W16.to_sint z*169)) 1:/#.
by rewrite /decode -modzMmr.
qed.

op barrett (a:int) : int = a - (a*20159 %/ 67108864)*3329.

lemma barrett_range (a:int) :
  -32768<=a<32768 => 0<=barrett a<3330.
proof.
move=> Ha.
have Hlo := lez_floor (a*20159) 67108864 _; first done.
have Hhi := ltz_ceil (a*20159) 67108864 _; first done.
rewrite /barrett.
smt().
qed.

lemma barrett_mod (a:int) : barrett a %% 3329 = a %% 3329.
proof.
rewrite /barrett (_ : a-(a*20159 %/ 67108864)*3329 =
  a+(-(a*20159 %/ 67108864))*3329) 1:/#.
by rewrite modzMDr.
qed.

lemma target_fqmul_exact (aa bb:int) :
  hoare [MLKEMRefTarget.M.__fqmul :
    W16.to_sint a=aa /\ W16.to_sint b=bb ==>
    W16.to_sint res=SignedReductions.SREDC (aa*bb)].
proof.
proc; wp; skip => &hr [#] /= Ha Hb.
rewrite /SignedReductions.SREDC SAR_sem16 SAR_sem16 /=.
rewrite smod_W32 smod_W32 smod_W16 W16.of_sintK
  /(`<<`) /sigextu32 /= Ha Hb.
rewrite W32.to_sintE W32.of_uintK W32.of_uintK W32.of_sintK
  qE /= !modz_dvd //= /SignedReductions.R /=.
have E0 : aa*bb*(62209*65536)=aa*bb*62209*65536 by ring.
rewrite E0.
have E1 : forall u c,
    (u*4294963967+c) %% 4294967296 = (c-u*3329) %% 4294967296.
+ move=> u c.
  have -> : u*4294963967+c=(c-u*3329)+u*4294967296 by ring.
  by rewrite modzMDr.
by rewrite E1.
qed.

lemma target_fqmul_lossless : islossless MLKEMRefTarget.M.__fqmul.
proof. proc; islossless. qed.

lemma word16_signed (a:W16.t) : W16.of_int (W16.to_sint a)=a.
proof.
apply (can_inj _ _ W16.to_uintK).
rewrite W16.of_uintK W16.to_sintE /W16.smod /=.
have Ha := W16.to_uint_cmp a.
case (32768<=W16.to_uint a) => Hsign.
+ rewrite (_ : W16.to_uint a-65536=W16.to_uint a+(-1)*65536) 1:/# modzMDr.
  exact (W16.to_uint_mod a).
exact (W16.to_uint_mod a).
qed.

lemma truncate_of_int (x:int) : truncateu16 (W32.of_int x)=W16.of_int x.
proof.
apply (can_inj _ _ W16.to_uintK).
rewrite /truncateu16 !W16.of_uintK W32.of_uintK modz_dvd //=.
qed.

lemma barrett_exact (aint:int) :
  hoare [MLKEMRefTarget.M.__barrett_reduce :
    W16.to_sint a=aint ==> W16.to_sint res=barrett aint].
proof.
proc; wp; skip => &hr <-.
rewrite /sigextu32 W32.of_intM SAR_sem26.
have Ha := W16.to_sint_cmp a{hr}.
have Hmul : W32.to_sint (W32.of_int (W16.to_sint a{hr}*20159)) =
  W16.to_sint a{hr}*20159.
+ apply W32.to_sintK_small; move: Ha; simplify; smt().
rewrite Hmul W32.of_intM truncate_of_int.
rewrite -{1}(word16_signed a{hr}) -W16.of_intN -W16.of_intD.
rewrite W16.of_sintK -smod_W16.
change (smod (barrett (W16.to_sint a{hr})) 65536 = barrett (W16.to_sint a{hr})).
apply smod_small; first done.
have Hb := barrett_range (W16.to_sint a{hr}) _; first by move: Ha; simplify; smt().
smt().
qed.

lemma barrett_lossless : islossless MLKEMRefTarget.M.__barrett_reduce.
proof. proc; islossless. qed.

lemma barrett_correct (aint:int) :
  -32768<=aint<32768 =>
  hoare [MLKEMRefTarget.M.__barrett_reduce : W16.to_sint a=aint ==>
    0<=W16.to_sint res<3330 /\ W16.to_sint res %% 3329=aint %% 3329].
proof.
move=> Ha.
have Hbound := barrett_range aint Ha.
have Hmod := barrett_mod aint.
by conseq (barrett_exact aint) => /#.
qed.
