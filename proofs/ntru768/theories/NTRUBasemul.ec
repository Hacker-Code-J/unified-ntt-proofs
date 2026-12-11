(* M20 R3b adapter: NTRU+768 ref poly_basemul (r3_basemul) block semantics.
   Reused unchanged: M11 NTRUPlus768BasemulProof.basemul_spec (word-level
   quartic block specification) and NTRUPlus768BasemulAlgebra
   .basemul_spec_algebra (its residue meaning). *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array4 BArray8 BArray192 BArray1536 SBArray192_192 R3Target NTRUInverseRadix2Common.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require import NTRUInverseRadix3.
import Ring.IntID IntOrder.

op rep8 (x : BArray8.t) : W16.t Array4.t = Array4.init (fun j => BArray8.get16 x j).

lemma get_set8 (a : BArray8.t) (i j : int) (w : W16.t) :
  0 <= i < 4 => BArray8.get16 (BArray8.set16 a i w) j = if i = j then w else BArray8.get16 a j.
proof.
move=> Hi.
change (BArray8.get16d (BArray8.set16d a (2 * i) w) (2 * j) =
  if i = j then w else BArray8.get16d a (2 * j)).
by rewrite BArray8.get_set16E 1:/# 1:/#.
qed.

lemma rep8_get (x : BArray8.t) (j : int) : 0 <= j < 4 => (rep8 x).[j] = BArray8.get16 x j.
proof. by move=> Hj; rewrite /rep8 Array4.initiE. qed.

lemma rep8_set (x : BArray8.t) (j : int) (v : W16.t) : 0 <= j < 4 =>
  rep8 (BArray8.set16 x j v) = (rep8 x).[j <- v].
proof.
move=> Hj; apply Array4.tP => k Hk.
by rewrite Array4.get_setE // !rep8_get // get_set8 // (eq_sym j k).
qed.

lemma getd8 (x : BArray8.t) (n : int) : 0 <= n < 8 => n %% 2 = 0 =>
  BArray8.get16d x n = (rep8 x).[n %/ 2].
proof. by move=> Hn He; rewrite rep8_get 1:/#; change (BArray8.get16d x n = BArray8.get16d x (2 * (n %/ 2))); smt(divz_eq). qed.

lemma setd8 (x : BArray8.t) (n : int) (v : W16.t) : 0 <= n < 8 => n %% 2 = 0 =>
  rep8 (BArray8.set16d x n v) = (rep8 x).[n %/ 2 <- v].
proof.
move=> Hn He; rewrite -rep8_set 1:/#.
change (rep8 (BArray8.set16d x n v) = rep8 (BArray8.set16d x (2 * (n %/ 2)) v)).
by rewrite {1}(_ : n = 2 * (n %/ 2)) 1:/#.
qed.

lemma basemul4_spec (Rr A B : BArray8.t) (Z : W16.t) :
  hoare [R3Target.M.bm____basemul4 : r = Rr /\ a = A /\ b = B /\ zeta_0 = Z ==>
    rep8 res = basemul_spec (rep8 Rr) (rep8 A) (rep8 B) Z].
proof.
proc; inline *; wp; skip => &hr [#] -> -> -> -> /=.
rewrite !getd8 // !setd8 //.
rewrite /basemul_spec /mul_i16 /montgomery_reduce /=.
apply Array4.tP => k Hk.
rewrite !Array4.get_setE //.
case (k = 3) => // E3.
case (k = 2) => // E2.
case (k = 1) => // E1.
by case (k = 0) => // /#.
qed.

op zlist : W16.t list = [(W16.of_int 223); (W16.of_int 1138); (W16.of_int (-1059)); (W16.of_int (-397)); (W16.of_int (-183)); (W16.of_int 1655); (W16.of_int 559); (W16.of_int (-1674)); (W16.of_int 277); (W16.of_int 933); (W16.of_int 1723); (W16.of_int 437); (W16.of_int (-1514)); (W16.of_int 242); (W16.of_int 1640); (W16.of_int 432); (W16.of_int (-1583)); (W16.of_int 696); (W16.of_int 774); (W16.of_int 1671); (W16.of_int 927); (W16.of_int 514); (W16.of_int 512); (W16.of_int 489); (W16.of_int 297); (W16.of_int 601); (W16.of_int 1473); (W16.of_int 1130); (W16.of_int 1322); (W16.of_int 871); (W16.of_int 760); (W16.of_int 1212); (W16.of_int (-312)); (W16.of_int (-352)); (W16.of_int 443); (W16.of_int 943); (W16.of_int 8); (W16.of_int 1250); (W16.of_int (-100)); (W16.of_int 1660); (W16.of_int (-31)); (W16.of_int 1206); (W16.of_int (-1341)); (W16.of_int (-1247)); (W16.of_int 444); (W16.of_int 235); (W16.of_int 1364); (W16.of_int (-1209)); (W16.of_int 361); (W16.of_int 230); (W16.of_int 673); (W16.of_int 582); (W16.of_int 1409); (W16.of_int 1501); (W16.of_int 1401); (W16.of_int 251); (W16.of_int 1022); (W16.of_int (-1063)); (W16.of_int 1053); (W16.of_int 1188); (W16.of_int 417); (W16.of_int (-1391)); (W16.of_int (-27)); (W16.of_int (-1626)); (W16.of_int 1685); (W16.of_int (-315)); (W16.of_int 1408); (W16.of_int (-1248)); (W16.of_int 400); (W16.of_int 274); (W16.of_int (-1543)); (W16.of_int 32); (W16.of_int (-1550)); (W16.of_int 1531); (W16.of_int (-1367)); (W16.of_int (-124)); (W16.of_int 1458); (W16.of_int 1379); (W16.of_int (-940)); (W16.of_int (-1681)); (W16.of_int 22); (W16.of_int 1709); (W16.of_int (-275)); (W16.of_int 1108); (W16.of_int 354); (W16.of_int (-1728)); (W16.of_int (-968)); (W16.of_int 858); (W16.of_int 1221); (W16.of_int (-218)); (W16.of_int 294); (W16.of_int (-732)); (W16.of_int (-1095)); (W16.of_int 892); (W16.of_int 1588); (W16.of_int (-779))].
op ztab (i : int) : W16.t = nth W16.zero zlist i.

lemma ztab_eq (i : int) : 0 <= i < 96 =>
  BArray192.get16 (SBArray192_192.get_sub16 bm__NTRUPLUS_ZETAS96 0) i = ztab i.
proof.
move=> Hi.
change (BArray192.get16d (SBArray192_192.get_sub bm__NTRUPLUS_ZETAS96 (2 * 0)) (2 * i) = ztab i).
rewrite SBArray192_192.get16d_get_sub 1:/# /=.
change (BArray192.get16 bm__NTRUPLUS_ZETAS96 i = ztab i).
by rewrite BArray192.get16_of_list16.
qed.

op blk (X : BArray1536.t) (k : int) : W16.t Array4.t = Array4.init (fun j => BArray1536.get16 X (4 * k + j)).
op zw (k : int) : W16.t = if k %% 2 = 0 then ztab (k %/ 2) else - ztab (k %/ 2).
op bm_ok (A B out : BArray1536.t) (k : int) =
  blk out k = basemul_spec witness (blk A k) (blk B k) (zw k).

lemma spec_out (o o' a b : W16.t Array4.t) (z : W16.t) : basemul_spec o a b z = basemul_spec o' a b z.
proof.
rewrite /basemul_spec /=; apply Array4.tP => k Hk.
rewrite !Array4.get_setE //.
by case (k = 3) => //; case (k = 2) => //; case (k = 1) => //; case (k = 0) => // /#.
qed.

lemma read_block (t : BArray8.t) (X : BArray1536.t) (k : int) :
  rep8 (BArray8.set16 (BArray8.set16 (BArray8.set16 (BArray8.set16 t 0 (BArray1536.get16 X (4 * k)))
          1 (BArray1536.get16 X (4 * k + 1))) 2 (BArray1536.get16 X (4 * k + 2))) 3 (BArray1536.get16 X (4 * k + 3))) =
  blk X k.
proof.
rewrite !rep8_set //; apply Array4.tP => j Hj.
rewrite !Array4.get_setE // /blk Array4.initiE //=.
by case (j = 3) => //; case (j = 2) => //; case (j = 1) => //; case (j = 0) => // /#.
qed.

lemma write_block (rp : BArray1536.t) (t : BArray8.t) (k : int) : 0 <= k < 192 =>
  let rp' = BArray1536.set16 (BArray1536.set16 (BArray1536.set16 (BArray1536.set16 rp (4 * k) (BArray8.get16 t 0))
              (4 * k + 1) (BArray8.get16 t 1)) (4 * k + 2) (BArray8.get16 t 2)) (4 * k + 3) (BArray8.get16 t 3) in
  blk rp' k = rep8 t /\ forall k', 0 <= k' < 192 => k' <> k => blk rp' k' = blk rp k'.
proof.
move=> Hk /=.
split.
+ apply Array4.tP => j Hj.
  rewrite /blk Array4.initiE //= !get_set16 1..4:/# rep8_get //.
  by case (j = 3) => [->|]; [|case (j = 2) => [->|]; [|case (j = 1) => [->|]; [|move=> *; have -> : j = 0 by smt()]]]; smt().
move=> k' Hk' Hne; apply Array4.tP => j Hj.
by rewrite /blk !Array4.initiE //= !get_set16 1..4:/# !ifF 1..4:/#.
qed.

lemma off_facts (i : W64.t) : W64.to_uint i < 96 =>
  let o = i `<<` W8.of_int 3 in
  W64.to_uint o = 4 * (2 * W64.to_uint i) /\
  W64.to_uint (o + W64.of_int 1) = 4 * (2 * W64.to_uint i) + 1 /\
  W64.to_uint (o + W64.of_int 2) = 4 * (2 * W64.to_uint i) + 2 /\
  W64.to_uint (o + W64.of_int 3) = 4 * (2 * W64.to_uint i) + 3 /\
  W64.to_uint (o + W64.of_int 4) = 4 * (2 * W64.to_uint i + 1) /\
  W64.to_uint (o + W64.of_int 4 + W64.of_int 1) = 4 * (2 * W64.to_uint i + 1) + 1 /\
  W64.to_uint (o + W64.of_int 4 + W64.of_int 2) = 4 * (2 * W64.to_uint i + 1) + 2 /\
  W64.to_uint (o + W64.of_int 4 + W64.of_int 3) = 4 * (2 * W64.to_uint i + 1) + 3.
proof.
move=> Hi /=.
have Hz : 0 <= W64.to_uint i by smt(W64.to_uint_cmp).
have O : W64.to_uint (i `<<` W8.of_int 3) = 4 * (2 * W64.to_uint i).
+ rewrite W64.shl_shlw // W64.to_uint_shl // modz_small /=; smt().
have A : forall (w : W64.t) c, 0 <= c < 8 => W64.to_uint w + c < 1024 =>
  W64.to_uint (w + W64.of_int c) = W64.to_uint w + c.
+ move=> w c Hc Hw; rewrite W64.to_uintD_small uint_small //; smt(W64.to_uint_cmp).
rewrite !A //; smt().
qed.

lemma poly_basemul_functional (A B : BArray1536.t) :
  hoare [R3Target.M.bm__jade_ntruplus_ntruplus768_amd64_ref_poly_basemul :
    ap = A /\ bp = B ==> forall k, 0 <= k < 192 => bm_ok A B res k].
proof.
proc.
while (ap = A /\ bp = B /\ zetasp = SBArray192_192.get_sub16 bm__NTRUPLUS_ZETAS96 0 /\
       0 <= W64.to_uint i <= 96 /\ forall k, 0 <= k < 2 * W64.to_uint i => bm_ok A B rp k).
+ wp.
  ecall (basemul4_spec tr ta tb (- zeta_0)).
  wp.
  ecall (basemul4_spec tr ta tb zeta_0).
  wp; skip => &hr [#] -> -> -> H0 H1 Hpre Hlt.
  have Hi : W64.to_uint i{hr} < 96 by move: Hlt; rewrite ultE uint_small.
  rewrite ztab_eq 1:/#.
  have [O0 [O1 [O2 [O3 [O4 [O5 [O6 O7]]]]]]] := off_facts i{hr} Hi.
  move: O0 O1 O2 O3 O4 O5 O6 O7 => /= O0 O1 O2 O3 O4 O5 O6 O7.
  rewrite O0 O1 O2 O3 O4 O5 O6 O7 !read_block.
  move=> t1 T1 t2 T2.
  have E1 := w64_inc (i{hr}) _; first smt().
  rewrite E1.
  have [W1a W1b] := write_block rp{hr} t1 (2 * W64.to_uint i{hr}) _; first smt().
  have [W2a W2b] := write_block (BArray1536.set16 (BArray1536.set16 (BArray1536.set16 (BArray1536.set16 rp{hr}
       (4 * (2 * W64.to_uint i{hr})) (BArray8.get16 t1 0)) (4 * (2 * W64.to_uint i{hr}) + 1) (BArray8.get16 t1 1))
       (4 * (2 * W64.to_uint i{hr}) + 2) (BArray8.get16 t1 2)) (4 * (2 * W64.to_uint i{hr}) + 3) (BArray8.get16 t1 3))
     t2 (2 * W64.to_uint i{hr} + 1) _; first smt().
  move: W1a W1b W2a W2b => /= W1a W1b W2a W2b.
  split; first smt().
  move=> k Hk; rewrite /bm_ok.
  have D1 : forall x, (2 * x + 1) %/ 2 = x by move=> x; rewrite (_ : 2 * x + 1 = 1 + x * 2) 1:#ring divzMDr.
  have M1 : forall x, (2 * x + 1) %% 2 = 1 by move=> x; rewrite (_ : 2 * x + 1 = 1 + x * 2) 1:#ring modzMDr.
  have D0 : forall x, (2 * x) %/ 2 = x by move=> x; rewrite mulzC mulzK.
  have M0 : forall x, (2 * x) %% 2 = 0 by move=> x; rewrite mulzC modzMl.
  case (k = 2 * W64.to_uint i{hr} + 1) => Ek.
  + rewrite Ek W2a T2 (spec_out _ witness) /zw.
    by rewrite M1 D1.
  rewrite W2b 1,2:/#.
  case (k = 2 * W64.to_uint i{hr}) => Ek'.
  + rewrite Ek' W1a T1 (spec_out _ witness) /zw.
    by rewrite M0 D0.
  rewrite W1b 1,2:/#.
  by apply Hpre; smt().
wp; skip => /> &hr.
split; first smt().
move=> i rp Hexit H0 H1 Hpre k Hk0 Hk1.
have Ei : W64.to_uint i = 96 by move: Hexit; rewrite ultE uint_small; smt().
by apply Hpre; smt().
qed.
