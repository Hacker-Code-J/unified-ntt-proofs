(* M20 R3 adapter: NTRU+768 ref inverse radix-3 stage. Each of the two loops
   maps (a0,a1,a2) at (B+i, B+i+128, B+i+256) to the unnormalised inverse
   ternary butterfly of the core extension MixedInverse (tinv). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1536 R3Target PolynomialBlock MixedInverse.
require import NTRUInverseArithmetic NTRUInverseRadix2Common.
require import NTRUPlus768BasemulProof.
import Ring.IntID IntOrder.

op omega_w : W16.t = W16.of_int 64650.

op [opaque] tern_ok (ap rp : BArray1536.t) (b : int) (y1 y2 : W16.t) (i : int) =
  -3 * 3457 <= observe rp (b + i) < 3 * 3457 /\
  -3457 <= observe rp (b + i + 128) < 3457 /\ -3457 <= observe rp (b + i + 256) < 3457 /\
  tinv 3457 (decode omega_w) (decode y1) (decode y2)
    (observe ap (b + i)) (observe ap (b + i + 128)) (observe ap (b + i + 256))
    (observe rp (b + i)) (observe rp (b + i + 128)) (observe rp (b + i + 256)).

lemma dec_mul (z : W16.t) (x : int) :
  (W16.to_sint z * x * 2775) %% 3457 = (x * decode z) %% 3457.
proof.
rewrite /decode (_ : W16.to_sint z * x * 2775 = x * (W16.to_sint z * 2775)) 1:#ring.
by rewrite modzMmr.
qed.

lemma tern_butterfly (y1 y2 a0 a1 a2 : W16.t) :
  -3457 < W16.to_sint y1 < 3457 => -3457 < W16.to_sint y2 < 3457 =>
  -3457 <= W16.to_sint a0 < 3457 => -3457 <= W16.to_sint a1 < 3457 =>
  -3457 <= W16.to_sint a2 < 3457 =>
  let t1 = montgomery_reduce (mul_i16 omega_w (a1 - a0)) in
  let t2 = montgomery_reduce (mul_i16 y1 (a2 - a0 + t1)) in
  let t3 = montgomery_reduce (mul_i16 y2 (a2 - a1 - t1)) in
  let r0 = a0 + a1 + a2 in
  -3 * 3457 <= W16.to_sint r0 < 3 * 3457 /\
  -3457 <= W16.to_sint t2 < 3457 /\ -3457 <= W16.to_sint t3 < 3457 /\
  tinv 3457 (decode omega_w) (decode y1) (decode y2)
    (W16.to_sint a0) (W16.to_sint a1) (W16.to_sint a2)
    (W16.to_sint r0) (W16.to_sint t2) (W16.to_sint t3).
proof.
move=> Hy1 Hy2 H0 H1 H2 /=.
have Eom : W16.to_sint omega_w = -886 by rewrite /omega_w W16.of_sintK /W16.smod.
have E10 : W16.to_sint (a1 - a0) = W16.to_sint a1 - W16.to_sint a0.
+ by apply W16.to_sintB_small; smt().
have [T1b T1c] := mont_mul omega_w (a1 - a0) _.
+ by rewrite Eom E10; smt().
pose t1 := montgomery_reduce (mul_i16 omega_w (a1 - a0)).
have E20 : W16.to_sint (a2 - a0 + t1) = W16.to_sint a2 - W16.to_sint a0 + W16.to_sint t1.
+ rewrite W16.to_sintD_small; first by rewrite W16.to_sintB_small; smt().
  by rewrite W16.to_sintB_small; smt().
have E21 : W16.to_sint (a2 - a1 - t1) = W16.to_sint a2 - W16.to_sint a1 - W16.to_sint t1.
+ rewrite W16.to_sintB_small; first by rewrite W16.to_sintB_small; smt().
  by rewrite W16.to_sintB_small; smt().
have [T2b T2c] := mont_mul y1 (a2 - a0 + t1) _.
+ rewrite E20.
  have : `|W16.to_sint y1 * (W16.to_sint a2 - W16.to_sint a0 + W16.to_sint t1)| <= 3457 * 10371.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have [T3b T3c] := mont_mul y2 (a2 - a1 - t1) _.
+ rewrite E21.
  have : `|W16.to_sint y2 * (W16.to_sint a2 - W16.to_sint a1 - W16.to_sint t1)| <= 3457 * 10371.
  - by rewrite normrM; apply ler_pmul; smt(normr_ge0).
  rewrite ler_norml; smt().
have Er0 : W16.to_sint (a0 + a1 + a2) = W16.to_sint a0 + W16.to_sint a1 + W16.to_sint a2.
+ rewrite W16.to_sintD_small; first by rewrite W16.to_sintD_small; smt().
  by rewrite W16.to_sintD_small; smt().
have Ct1 : W16.to_sint t1 %% 3457 = ((W16.to_sint a1 - W16.to_sint a0) * decode omega_w) %% 3457.
+ by rewrite /t1 T1c E10 dec_mul.
rewrite Er0.
split; first smt().
split; first exact T2b.
split; first exact T3b.
split; first done.
split.
+ rewrite T2c dec_mul E20 mulrC.
  apply mod_mul_eq; first done.
  apply mod_add_eq; first done.
  by rewrite Ct1 mulrC.
rewrite T3c dec_mul E21 mulrC.
apply mod_mul_eq; first done.
rewrite (_ : W16.to_sint a2 - W16.to_sint a1 - W16.to_sint t1 =
             (W16.to_sint a2 - W16.to_sint a1) + (- W16.to_sint t1)) 1:#ring.
rewrite (_ : W16.to_sint a2 - W16.to_sint a1 - decode omega_w * (W16.to_sint a1 - W16.to_sint a0) =
             (W16.to_sint a2 - W16.to_sint a1) + (- (decode omega_w * (W16.to_sint a1 - W16.to_sint a0)))) 1:#ring.
apply mod_add_eq; first done.
by rewrite -modzNm Ct1 modzNm mulrC.
qed.

op t1w (a0 a1 : W16.t) = montgomery_reduce (mul_i16 omega_w (a1 - a0)).
op t2w (y1 a0 a1 a2 : W16.t) = montgomery_reduce (mul_i16 y1 (a2 - a0 + t1w a0 a1)).
op t3w (y2 a0 a1 a2 : W16.t) = montgomery_reduce (mul_i16 y2 (a2 - a1 - t1w a0 a1)).

op twrite (rp : BArray1536.t) (p : int) (y1 y2 : W16.t) =
  let a0 = BArray1536.get16 rp p in
  let a1 = BArray1536.get16 rp (p + 128) in
  let a2 = BArray1536.get16 rp (p + 256) in
  BArray1536.set16 (BArray1536.set16 (BArray1536.set16 rp p (a0 + a1 + a2))
    (p + 128) (t2w y1 a0 a1 a2)) (p + 256) (t3w y2 a0 a1 a2).

op t_untouched (ap rp : BArray1536.t) (b k : int) =
  forall j, b <= j < b + 384 =>
    !(b <= j < b + k) => !(b + 128 <= j < b + 128 + k) => !(b + 256 <= j < b + 256 + k) =>
    observe rp j = observe ap j.

lemma tern_ok_frame (ap rp rq : BArray1536.t) (b : int) (y1 y2 : W16.t) (i : int) :
  observe rq (b + i) = observe rp (b + i) =>
  observe rq (b + i + 128) = observe rp (b + i + 128) =>
  observe rq (b + i + 256) = observe rp (b + i + 256) =>
  tern_ok ap rp b y1 y2 i => tern_ok ap rq b y1 y2 i.
proof. by move=> E0 E1 E2; rewrite /tern_ok E0 E1 E2. qed.

lemma tern_step (ap rp : BArray1536.t) (b : int) (y1 y2 : W16.t) (i : int) :
  (b = 0 \/ b = 384) => 0 <= i < 128 => input_bound ap =>
  -3457 < W16.to_sint y1 < 3457 => -3457 < W16.to_sint y2 < 3457 =>
  (forall k, 0 <= k < i => tern_ok ap rp b y1 y2 k) => t_untouched ap rp b i =>
  (forall k, 0 <= k < i + 1 => tern_ok ap (twrite rp (b + i) y1 y2) b y1 y2 k) /\
  t_untouched ap (twrite rp (b + i) y1 y2) b (i + 1) /\
  (forall j, 0 <= j < 768 => !(b <= j < b + 384) =>
     observe (twrite rp (b + i) y1 y2) j = observe rp j).
proof.
move=> Hb Hi Hin Hy1 Hy2 Hpre Hun.
have G : forall j, 0 <= j < 768 => j <> b + i => j <> b + i + 128 => j <> b + i + 256 =>
  observe (twrite rp (b + i) y1 y2) j = observe rp j.
+ move=> j Hj H0 H1 H2.
  by rewrite /twrite /observe /= get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/#.
have E0 := Hun (b + i) _ _ _ _; first 4 smt().
have E1 := Hun (b + i + 128) _ _ _ _; first 4 smt().
have E2 := Hun (b + i + 256) _ _ _ _; first 4 smt().
have R0 : -3457 <= W16.to_sint (BArray1536.get16 rp (b + i)) < 3457.
+ by have := Hin (b + i) _; [smt() | rewrite /bounded -E0 /observe].
have R1 : -3457 <= W16.to_sint (BArray1536.get16 rp (b + i + 128)) < 3457.
+ by have := Hin (b + i + 128) _; [smt() | rewrite /bounded -E1 /observe].
have R2 : -3457 <= W16.to_sint (BArray1536.get16 rp (b + i + 256)) < 3457.
+ by have := Hin (b + i + 256) _; [smt() | rewrite /bounded -E2 /observe].
split.
+ move=> k Hk.
  case (k < i) => Hlt.
  - apply (tern_ok_frame ap rp (twrite rp (b + i) y1 y2) b y1 y2 k).
    * by rewrite G; smt().
    * by rewrite G; smt().
    * by rewrite G; smt().
    by apply Hpre; smt().
  have -> : k = i by smt().
  have Hr : 0 <= b + i /\ b + i + 256 < 768 by smt().
  rewrite /tern_ok /observe /twrite /=.
  rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
  rewrite get_set16 1:/# ifF 1:/# get_set16 1:/# /=.
  rewrite get_set16 1:/# /=.
  have Hc := tern_butterfly y1 y2 _ _ _ Hy1 Hy2 R0 R1 R2.
  move: E0 E1 E2; rewrite /observe => E0 E1 E2.
  rewrite -E0 -E1 -E2.
  by move: Hc; rewrite /t2w /t3w /t1w /=.
split.
+ move=> j Hj H0 H1 H2.
  rewrite G 1:/# 1:/# 1:/# 1:/#.
  by apply Hun; smt().
by move=> j Hj Hout; apply G; smt().
qed.

op y4w : W16.t = W16.of_int 64828.
op y5w : W16.t = W16.of_int 682.
op y2w : W16.t = W16.of_int 64854.
op y3w : W16.t = W16.of_int 65288.

op tern_post (ap rp : BArray1536.t) =
  (forall k, 0 <= k < 128 => tern_ok ap rp 0 y4w y5w k) /\
  (forall k, 0 <= k < 128 => tern_ok ap rp 384 y2w y3w k).

lemma yranges :
  (-3457 < W16.to_sint y4w < 3457) /\ (-3457 < W16.to_sint y5w < 3457) /\
  (-3457 < W16.to_sint y2w < 3457) /\ (-3457 < W16.to_sint y3w < 3457).
proof. by rewrite /y4w /y5w /y2w /y3w !W16.of_sintK /W16.smod. qed.

lemma w64_add (i : W64.t) (c : int) : 0 <= c => W64.to_uint i + c < 1024 =>
  W64.to_uint (i + W64.of_int c) = W64.to_uint i + c.
proof.
move=> Hc Hi.
rewrite W64.to_uintD_small uint_small //; smt(W64.to_uint_cmp).
qed.

lemma w64_inc (i : W64.t) : W64.to_uint i < 1024 => W64.to_uint (i + W64.one) = W64.to_uint i + 1.
proof.
move=> Hi.
have O : W64.to_uint W64.one = 1 by rewrite (_ : W64.one = W64.of_int 1) // W64.to_uint1.
have := W64.to_uintD_small i W64.one _; first by rewrite O; smt(W64.to_uint_cmp).
by rewrite O.
qed.

lemma radix3_functional (ap : BArray1536.t) : input_bound ap =>
  hoare [R3Target.M.inv__Radix3__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix3 :
    rp = ap ==> tern_post ap res].
proof.
move=> Hin.
have [Y4 [Y5 [Y2 Y3]]] := yranges.
proc.
seq 3 : ((forall k, 0 <= k < 128 => tern_ok ap rp 0 y4w y5w k) /\
         (forall j, 384 <= j < 768 => observe rp j = observe ap j)).
+ while (0 <= W64.to_uint i <= 128 /\
         (forall k, 0 <= k < W64.to_uint i => tern_ok ap rp 0 y4w y5w k) /\
         t_untouched ap rp 0 (W64.to_uint i) /\
         (forall j, 384 <= j < 768 => observe rp j = observe ap j)).
  - wp.
    ecall (radix3_montgomery acc). ecall (radix3_mul_i16 y5w td).
    wp.
    ecall (radix3_montgomery acc). ecall (radix3_mul_i16 y4w td).
    wp.
    ecall (radix3_montgomery acc). ecall (radix3_mul_i16 omega_w td).
    wp; skip => /> &hr H0 H1 Hpre Hun Hkeep Hlt.
    have Hi : W64.to_uint i{hr} < 128 by move: Hlt; rewrite ultE uint_small.
    have [S1 [S2 S3]] := tern_step ap rp{hr} 0 y4w y5w (W64.to_uint i{hr}) _ _ Hin Y4 Y5 Hpre Hun; first 2 smt().
    rewrite (w64_add _ 128) 1,2:/# (w64_add _ 256) 1,2:/# w64_inc 1:/#.
    move: S1 S2 S3; rewrite /twrite /t2w /t3w /t1w /= => S1 S2 S3.
    split; first smt().
    split; first by move=> k Hk0 Hk1; apply S1; smt().
    split; first exact S2.
    by move=> j Hj0 Hj1; rewrite S3 1,2:/#; apply Hkeep.
  wp; skip => />.
  split; first smt().
  move=> i rp Hexit H0 H1 Hpre Hun Hkeep k Hk0 Hk1.
  have Ei : W64.to_uint i = 128 by move: Hexit; rewrite ultE uint_small; smt().
  by apply Hpre; smt().
while (384 <= W64.to_uint i <= 512 /\
       (forall k, 0 <= k < 128 => tern_ok ap rp 0 y4w y5w k) /\
       (forall k, 0 <= k < W64.to_uint i - 384 => tern_ok ap rp 384 y2w y3w k) /\
       t_untouched ap rp 384 (W64.to_uint i - 384)).
+ wp.
  ecall (radix3_montgomery acc). ecall (radix3_mul_i16 y3w td).
  wp.
  ecall (radix3_montgomery acc). ecall (radix3_mul_i16 y2w td).
  wp.
  ecall (radix3_montgomery acc). ecall (radix3_mul_i16 omega_w td).
  wp; skip => /> &hr H0 H1 Hfirst Hpre Hun Hlt.
  have Hi : W64.to_uint i{hr} < 512 by move: Hlt; rewrite ultE uint_small.
  have [S1 [S2 S3]] := tern_step ap rp{hr} 384 y2w y3w (W64.to_uint i{hr} - 384) _ _ Hin Y2 Y3 Hpre Hun;
    first 2 smt().
  move: S1 S2 S3; rewrite (_ : 384 + (W64.to_uint i{hr} - 384) = W64.to_uint i{hr}) 1:/#.
  rewrite (w64_add _ 128) 1,2:/# (w64_add _ 256) 1,2:/# w64_inc 1:/#.
  rewrite /twrite /t2w /t3w /t1w /= => S1 S2 S3.
  split; first smt().
  split.
  - move=> k Hk0 Hk1.
    apply (tern_ok_frame ap rp{hr} _ 0 y4w y5w k).
    * by rewrite S3 1,2:/#.
    * by rewrite S3 1,2:/#.
    * by rewrite S3 1,2:/#.
    by apply Hfirst.
  split; first by move=> k Hk0 Hk1; apply S1; smt().
  by move: S2; rewrite (_ : W64.to_uint i{hr} + 1 - 384 = W64.to_uint i{hr} - 384 + 1) 1:/#.
wp; skip => /> &hr Hfirst Hkeep.
split.
+ split; first smt().
  by rewrite /t_untouched => j Hj _ _ _; apply Hkeep; smt().
move=> i rp Hexit H0 H1 Hf Hpre Hun.
have Ei : W64.to_uint i = 512 by move: Hexit; rewrite ultE uint_small; smt().
by move=> k Hk0 Hk1; apply Hpre; smt().
qed.
