(* Source-specific prefix-loop proof rechecked without the former whole-stage theorem.
   The loop proof script is adapted from the pinned project; scalar and prefix
   support remain imported. This is not an unchanged generic source generator. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 NTRUPlus768NTTRadix3.
require import NTRUPlus768BasemulProof NTRUPlus768BasemulAlgebra.
require import NTRUPlus768NTTSchedule.
require import NTRUPlus768NTTRadix3Proof NTRUPlus768NTTRadix3Algebra.
import Ring.IntID IntOrder.

lemma generated_radix3_word_functional
    (rp0 : W16.t Array768.t) :
  hoare [NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
    rp = rp0 ==> res = radix3_spec rp0].
proof.
  proc.
  seq 3 : (rp = radix3_first_spec rp0).
  + seq 2 : (rp = radix3_prefix_spec rp0 0 0 zeta2 zeta3 /\ i = W64.of_int 0).
    + auto => />.
      by rewrite radix3_prefix_zero.
    while (0 <= W64.to_uint i <= block /\
           rp = radix3_prefix_spec rp0 0 (W64.to_uint i) zeta2 zeta3); last first.
    + skip => &hr [Hrp Hi].
      split.
      + split.
        - rewrite Hi W64.to_uint0; smt().
        by rewrite Hi W64.to_uint0; exact Hrp.
      move=> i1 rp1 Hexit [Hi1 Hrp1].
      rewrite W64.ultE /= in Hexit.
      have Hiend : W64.to_uint i1 = block by smt().
      rewrite /radix3_first_spec.
      smt().
    inline NTRUPlus768NTTRadix3.M.__mul_i16
           NTRUPlus768NTTRadix3.M.__montgomery_reduce.
    auto => /> &hr Hi Hrp Hloop.
    rewrite W64.ultE /= in Hloop.
    have Hidx : 0 <= W64.to_uint i{hr} < block by smt().
    have Hget0 :
        (radix3_prefix_spec rp0 0 (W64.to_uint i{hr}) zeta2 zeta3)
          .[W64.to_uint i{hr}] = rp0.[W64.to_uint i{hr}].
    + apply radix3_prefix_curr0; smt().
    have Hget1 :
        (radix3_prefix_spec rp0 0 (W64.to_uint i{hr}) zeta2 zeta3)
          .[W64.to_uint i{hr} + block] =
        rp0.[W64.to_uint i{hr} + block].
    + have -> : W64.to_uint i{hr} + block =
          0 + block + W64.to_uint i{hr} by smt().
      apply radix3_prefix_curr1; smt().
    have Hget2 :
        (radix3_prefix_spec rp0 0 (W64.to_uint i{hr}) zeta2 zeta3)
          .[W64.to_uint i{hr} + double_block] =
        rp0.[W64.to_uint i{hr} + double_block].
    + have -> : W64.to_uint i{hr} + double_block =
          0 + double_block + W64.to_uint i{hr} by smt().
      apply radix3_prefix_curr2; smt().
    have Hnext : W64.to_uint (i{hr} + W64.one) = W64.to_uint i{hr} + 1.
    + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
    have Haddr1 : W64.to_uint (i{hr} + W64.of_int 128) =
        W64.to_uint i{hr} + 128.
    + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
    have Haddr2 : W64.to_uint (i{hr} + W64.of_int 256) =
        W64.to_uint i{hr} + 256.
    + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
    have Hstep :
        (radix3_prefix_spec rp0 0 (W64.to_uint i{hr}) zeta2 zeta3)
          .[0 + W64.to_uint i{hr} <-
            (radix3_block_at rp0 0 zeta2 zeta3 (W64.to_uint i{hr})).`1]
          .[0 + block + W64.to_uint i{hr} <-
            (radix3_block_at rp0 0 zeta2 zeta3 (W64.to_uint i{hr})).`2]
          .[0 + double_block + W64.to_uint i{hr} <-
            (radix3_block_at rp0 0 zeta2 zeta3 (W64.to_uint i{hr})).`3] =
        radix3_prefix_spec rp0 0 (W64.to_uint i{hr} + 1) zeta2 zeta3.
    + apply radix3_prefix_step; smt().
    split.
    + rewrite Hnext; smt(W64.to_uint_cmp).
    rewrite Hnext.
    rewrite -Hstep.
    rewrite /radix3_block_at /radix3_block /radix3_mul /block /double_block.
    rewrite Hget0.
    rewrite Haddr1 Haddr2.
    rewrite /block in Hget1.
    rewrite /double_block in Hget2.
    rewrite Hget1 Hget2.
    rewrite /zeta2 /zeta3 /omega /mul_i16 /montgomery_reduce.
    rewrite /=.
    smt().
  seq 1 : (rp = radix3_first_spec rp0 /\ i = W64.of_int second_base).
  + auto => />.
  while (second_base <= W64.to_uint i <= second_base + block /\
         rp = radix3_prefix_spec (radix3_first_spec rp0) second_base
              (W64.to_uint i - second_base) zeta4 zeta5); last first.
  + skip => &hr [Hi Hrp].
    split.
    + split.
      - rewrite Hrp /second_base /block /=; smt().
      rewrite Hrp /second_base /=.
      rewrite radix3_prefix_zero 1:/#.
      exact Hi.
    move=> i1 rp1 Hexit [Hi1 Hrp1].
    rewrite W64.ultE /= in Hexit.
    have Hiend : W64.to_uint i1 = second_base + block by smt().
    rewrite /radix3_spec /radix3_second_spec.
    smt().
  inline NTRUPlus768NTTRadix3.M.__mul_i16
         NTRUPlus768NTTRadix3.M.__montgomery_reduce.
  auto => /> &hr Hi Hrp Hloop.
  rewrite W64.ultE /= in Hloop.
  have Hidx :
      0 <= W64.to_uint i{hr} - second_base < block by smt().
  have Hcurri : W64.to_uint i{hr} = second_base + (W64.to_uint i{hr} - second_base)
    by smt().
  have Hget0 :
      (radix3_prefix_spec (radix3_first_spec rp0) second_base
        (W64.to_uint i{hr} - second_base) zeta4 zeta5)
        .[W64.to_uint i{hr}] =
      (radix3_first_spec rp0).[W64.to_uint i{hr}].
  + rewrite Hcurri.
    apply radix3_prefix_curr0; smt().
  have Hget1 :
      (radix3_prefix_spec (radix3_first_spec rp0) second_base
        (W64.to_uint i{hr} - second_base) zeta4 zeta5)
        .[W64.to_uint i{hr} + block] =
      (radix3_first_spec rp0).[W64.to_uint i{hr} + block].
  + rewrite Hcurri.
    have -> : second_base + (W64.to_uint i{hr} - second_base) + block =
        second_base + block + (W64.to_uint i{hr} - second_base) by smt().
    apply radix3_prefix_curr1; smt().
  have Hget2 :
      (radix3_prefix_spec (radix3_first_spec rp0) second_base
        (W64.to_uint i{hr} - second_base) zeta4 zeta5)
        .[W64.to_uint i{hr} + double_block] =
      (radix3_first_spec rp0).[W64.to_uint i{hr} + double_block].
  + rewrite Hcurri.
    have -> : second_base + (W64.to_uint i{hr} - second_base) + double_block =
        second_base + double_block + (W64.to_uint i{hr} - second_base) by smt().
    apply radix3_prefix_curr2; smt().
  have Hnext : W64.to_uint (i{hr} + W64.one) - second_base =
      (W64.to_uint i{hr} - second_base) + 1.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  have Haddr1 : W64.to_uint (i{hr} + W64.of_int 128) =
      W64.to_uint i{hr} + 128.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  have Haddr2 : W64.to_uint (i{hr} + W64.of_int 256) =
      W64.to_uint i{hr} + 256.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  have Hstep :
      (radix3_prefix_spec (radix3_first_spec rp0) second_base
        (W64.to_uint i{hr} - second_base) zeta4 zeta5)
        .[second_base + (W64.to_uint i{hr} - second_base) <-
          (radix3_block_at (radix3_first_spec rp0) second_base zeta4 zeta5
            (W64.to_uint i{hr} - second_base)).`1]
        .[second_base + block + (W64.to_uint i{hr} - second_base) <-
          (radix3_block_at (radix3_first_spec rp0) second_base zeta4 zeta5
            (W64.to_uint i{hr} - second_base)).`2]
        .[second_base + double_block + (W64.to_uint i{hr} - second_base) <-
          (radix3_block_at (radix3_first_spec rp0) second_base zeta4 zeta5
            (W64.to_uint i{hr} - second_base)).`3] =
      radix3_prefix_spec (radix3_first_spec rp0) second_base
        ((W64.to_uint i{hr} - second_base) + 1) zeta4 zeta5.
  + apply radix3_prefix_step; smt().
  split.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  rewrite Hnext.
  rewrite -Hstep.
  rewrite /radix3_block_at /radix3_block /radix3_mul /block /double_block.
  rewrite Hget0.
  rewrite Haddr1 Haddr2.
  rewrite /block in Hget1.
  rewrite /double_block in Hget2.
  rewrite Hget1 Hget2.
  rewrite /zeta4 /zeta5 /omega /mul_i16 /montgomery_reduce.
  rewrite /second_base /=.
  smt().
qed.

(* A local block interface, independent of the former whole-stage algebra lemma. *)
op generated_pick (t:W16.t * W16.t * W16.t) (s:int) : W16.t =
  if s=0 then t.`1 else if s=1 then t.`2 else t.`3.
op generated_z1 (b:int) : W16.t = if b=0 then zeta2 else zeta4.
op generated_z2 (b:int) : W16.t = if b=0 then zeta3 else zeta5.
op generated_radix3_exp (b s:int) : int = (if b=0 then 32 else 160)+192*s.
op generated_radix3_root (b s:int) : int = 22^(generated_radix3_exp b s) %% 3457.
op generated_triple (p:W16.t Array768.t) (b i:int) =
  radix3_block (generated_z1 b) (generated_z2 b)
    p.[384*b+i] p.[384*b+128+i] p.[384*b+256+i].
op generated_output_shape (p:W16.t Array768.t) =
  forall j, 0<=j<768 =>
    if j<384 then -4*q<=coeff p.[j]<4*q else -5*q<=coeff p.[j]<5*q.
op generated_radix3_relation (ap out:W16.t Array768.t) =
  generated_output_shape out /\
  forall b s i, 0<=b<2 => 0<=s<3 => 0<=i<128 =>
    coeff out.[384*b+128*s+i] %% q =
      (coeff ap.[384*b+i] +
       generated_radix3_root b s*coeff ap.[384*b+128+i] +
       (generated_radix3_root b s)^2*coeff ap.[384*b+256+i]) %% q.

lemma generated_prefix_get (p:W16.t Array768.t) (base i s:int) (z1 z2:W16.t) :
  0<=base<=384 => 0<=i<128 => 0<=s<3 =>
  (radix3_prefix_spec p base 128 z1 z2).[base+128*s+i] =
    generated_pick (radix3_block z1 z2 p.[base+i] p.[base+128+i] p.[base+256+i]) s.
proof.
move=> Hb Hi Hs.
rewrite /radix3_prefix_spec /generated_pick /block /double_block Array768.initiE 1:/#.
case (s=0) => Es.
+ rewrite Es /= ifT 1:/# /radix3_block_at /block /double_block /=.
  have -> : base+i-base=i by ring.
  smt().
case (s=1) => Es1.
+ rewrite Es1 /= ifF 1:/# ifT 1:/# /radix3_block_at /block /double_block /=.
  have -> : base+128+i-base-128=i by ring.
  smt().
have -> : s=2 by smt().
rewrite /= ifF 1:/# ifF 1:/# ifT 1:/# /radix3_block_at /block /double_block /=.
have -> : base+256+i-base-256=i by ring.
smt().
qed.

lemma generated_spec_get (p:W16.t Array768.t) (b s i:int) :
  0<=b<2 => 0<=s<3 => 0<=i<128 =>
  (radix3_spec p).[384*b+128*s+i] = generated_pick (generated_triple p b i) s.
proof.
move=> Hb Hs Hi.
case (b=0) => Eb.
+ rewrite Eb /= /radix3_spec radix3_second_spec_before 1:/#.
  have H := generated_prefix_get p 0 i s zeta2 zeta3 _ Hi Hs; first done.
  by move: H; rewrite /radix3_first_spec /block /generated_triple
    /generated_z1 /generated_z2 /=.
have -> : b=1 by smt().
have H := generated_prefix_get (radix3_first_spec p) 384 i s zeta4 zeta5 _ Hi Hs;
  first done.
move: H; rewrite !radix3_first_spec_far 1,2,3:/#.
by rewrite /radix3_spec /radix3_second_spec /second_base /block
  /generated_triple /generated_z1 /generated_z2 /=.
qed.

op generated_math_pick (t:int * int * int) (s:int) =
  if s=0 then t.`1 else if s=1 then t.`2 else t.`3.
op generated_math (b s x0 x1 x2:int) =
  generated_math_pick (radix3_block_math x0 x1 x2
    (if b=0 then radix3_zeta2_root else radix3_zeta4_root)
    (if b=0 then radix3_zeta3_root else radix3_zeta5_root)) s.

lemma generated_math_polynomial (b s x0 x1 x2:int) :
  0<=b<2 => 0<=s<3 =>
  generated_math b s x0 x1 x2 %% q =
    (x0+generated_radix3_root b s*x1+(generated_radix3_root b s)^2*x2) %% q.
proof.
move=> Hb Hs.
case (b=0) => Eb.
+ rewrite Eb.
  case (s=0) => E0.
  + rewrite E0.
    rewrite /generated_math /generated_math_pick /radix3_block_math
      /generated_radix3_root /generated_radix3_exp /radix3_zeta2_root
      /radix3_zeta3_root /radix3_zeta4_root /radix3_zeta5_root
      /radix3_omega_root /zeta_root /q /=; smt().
  case (s=1) => E1.
  + rewrite E1.
    rewrite /generated_math /generated_math_pick /radix3_block_math
      /generated_radix3_root /generated_radix3_exp /radix3_zeta2_root
      /radix3_zeta3_root /radix3_zeta4_root /radix3_zeta5_root
      /radix3_omega_root /zeta_root /q /=; smt().
  have -> : s=2 by smt().
  rewrite /generated_math /generated_math_pick /radix3_block_math
    /generated_radix3_root /generated_radix3_exp /radix3_zeta2_root
    /radix3_zeta3_root /radix3_zeta4_root /radix3_zeta5_root
    /radix3_omega_root /zeta_root /q /=; smt().
have -> : b=1 by smt().
case (s=0) => E0.
+ rewrite E0.
  rewrite /generated_math /generated_math_pick /radix3_block_math
    /generated_radix3_root /generated_radix3_exp /radix3_zeta2_root
    /radix3_zeta3_root /radix3_zeta4_root /radix3_zeta5_root
    /radix3_omega_root /zeta_root /q /=; smt().
case (s=1) => E1.
+ rewrite E1.
  rewrite /generated_math /generated_math_pick /radix3_block_math
    /generated_radix3_root /generated_radix3_exp /radix3_zeta2_root
    /radix3_zeta3_root /radix3_zeta4_root /radix3_zeta5_root
    /radix3_omega_root /zeta_root /q /=; smt().
have -> : s=2 by smt().
rewrite /generated_math /generated_math_pick /radix3_block_math
  /generated_radix3_root /generated_radix3_exp /radix3_zeta2_root
  /radix3_zeta3_root /radix3_zeta4_root /radix3_zeta5_root
  /radix3_omega_root /zeta_root /q /=; smt().
qed.

lemma generated_triple_algebra (p:W16.t Array768.t) (b i:int) :
  stage1_output_shape p => 0<=b<2 => 0<=i<128 =>
  forall s, 0<=s<3 =>
    -(4+b)*q<=coeff (generated_pick (generated_triple p b i) s)<(4+b)*q /\
    coeff (generated_pick (generated_triple p b i) s) %% q =
      (coeff p.[384*b+i]+
       generated_radix3_root b s*coeff p.[384*b+128+i]+
       (generated_radix3_root b s)^2*coeff p.[384*b+256+i]) %% q.
proof.
move=> Hshape Hb Hi s Hs.
have Hword :
  -(4+b)*q<=coeff (generated_triple p b i).`1<(4+b)*q /\
  -(4+b)*q<=coeff (generated_triple p b i).`2<(4+b)*q /\
  -(4+b)*q<=coeff (generated_triple p b i).`3<(4+b)*q /\
  coeff (generated_triple p b i).`1 %% q =
    generated_math b 0 (coeff p.[384*b+i]) (coeff p.[384*b+128+i])
      (coeff p.[384*b+256+i]) %% q /\
  coeff (generated_triple p b i).`2 %% q =
    generated_math b 1 (coeff p.[384*b+i]) (coeff p.[384*b+128+i])
      (coeff p.[384*b+256+i]) %% q /\
  coeff (generated_triple p b i).`3 %% q =
    generated_math b 2 (coeff p.[384*b+i]) (coeff p.[384*b+128+i])
      (coeff p.[384*b+256+i]) %% q.
+ case (b=0) => Eb.
  - rewrite Eb /generated_triple /generated_z1 /generated_z2
      /generated_math /generated_math_pick /radix3_block_math /=.
    have H0 := stage1_output_shape_before p i Hshape _; first by rewrite /second_base; smt().
    have H1 := stage1_output_shape_before p (128+i) Hshape _; first by rewrite /second_base; smt().
    have H2 := stage1_output_shape_before p (256+i) Hshape _; first by rewrite /second_base; smt().
    exact (radix3_block_algebra 2 zeta2 zeta3 p.[i] p.[128+i] p.[256+i]
      radix3_zeta2_root radix3_zeta3_root _ H0 H1 H2
      radix3_zeta2_in_qrange radix3_zeta3_in_qrange
      radix3_zeta2_montgomery_meaning radix3_zeta3_montgomery_meaning).
  have -> : b=1 by smt().
  rewrite /generated_triple /generated_z1 /generated_z2
    /generated_math /generated_math_pick /radix3_block_math /=.
  have H0 := stage1_output_shape_after p (384+i) Hshape _; first by rewrite /second_base; smt().
  have H1 := stage1_output_shape_after p (512+i) Hshape _; first by rewrite /second_base; smt().
  have H2 := stage1_output_shape_after p (640+i) Hshape _; first by rewrite /second_base; smt().
  exact (radix3_block_algebra 3 zeta4 zeta5 p.[384+i] p.[512+i] p.[640+i]
    radix3_zeta4_root radix3_zeta5_root _ H0 H1 H2
    radix3_zeta4_in_qrange radix3_zeta5_in_qrange
    radix3_zeta4_montgomery_meaning radix3_zeta5_montgomery_meaning).
have [Hr0 [Hr1 [Hr2 [Hc0 [Hc1 Hc2]]]]] := Hword.
have Hpoly := generated_math_polynomial b s (coeff p.[384*b+i])
  (coeff p.[384*b+128+i]) (coeff p.[384*b+256+i]) Hb Hs.
case (s=0) => Es.
+ rewrite Es /generated_pick /=.
  split; first exact Hr0.
  rewrite Hc0.
  by move: Hpoly; rewrite Es /=.
case (s=1) => Es1.
+ rewrite Es1 /generated_pick /=.
  split; first exact Hr1.
  rewrite Hc1.
  by move: Hpoly; rewrite Es1 /=.
have Es2 : s=2 by smt().
rewrite Es2 /generated_pick /=.
split; first exact Hr2.
rewrite Hc2.
by move: Hpoly; rewrite Es2 /=.
qed.

lemma generated_index (j:int) :
  0<=j<768 => exists b s i,
    0<=b<2 /\ 0<=s<3 /\ 0<=i<128 /\ j=384*b+128*s+i.
proof.
move=> Hj.
case (j<128) => H0.
+ exists 0; exists 0; exists j; smt().
case (j<256) => H1.
+ exists 0; exists 1; exists (j-128); smt().
case (j<384) => H2.
+ exists 0; exists 2; exists (j-256); smt().
case (j<512) => H3.
+ exists 1; exists 0; exists (j-384); smt().
case (j<640) => H4.
+ exists 1; exists 1; exists (j-512); smt().
exists 1; exists 2; exists (j-640); smt().
qed.

lemma generated_spec_relation (p:W16.t Array768.t) :
  stage1_output_shape p => generated_radix3_relation p (radix3_spec p).
proof.
move=> Hshape; split.
+ move=> j Hj.
  have [b s i [Hb [Hs [Hi Ej]]]] := generated_index j Hj.
  have [Hbound _] := generated_triple_algebra p b i Hshape Hb Hi s Hs.
  rewrite Ej generated_spec_get 1:Hb 1:Hs 1:Hi.
  case (b=0) => Eb.
  - rewrite ifT 1:/#; smt().
  have Hb1 : b=1 by smt().
  rewrite ifF 1:/#; smt().
move=> b s i Hb Hs Hi.
rewrite generated_spec_get 1:Hb 1:Hs 1:Hi.
have [_ Hcong] := generated_triple_algebra p b i Hshape Hb Hi s Hs.
exact Hcong.
qed.

lemma generated_radix3_functional (ap:W16.t Array768.t) :
  stage1_output_shape ap =>
  hoare [NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
    rp=ap ==> generated_radix3_relation ap res].
proof.
move=> Hshape.
conseq (generated_radix3_word_functional ap) => />.
have [Hbound Hpoint] := generated_spec_relation ap Hshape.
split; first exact Hbound.
move=> b s i Hb0 Hb1 Hs0 Hs1 Hi0 Hi1.
have H := Hpoint b s i _ _ _; first 3 smt().
by move: H; rewrite /=.
qed.

lemma generated_radix3_lossless :
  islossless NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3.
proof. exact ntt_radix3_lossless. qed.

lemma generated_radix3_total (ap:W16.t Array768.t) :
  stage1_output_shape ap =>
  phoare [NTRUPlus768NTTRadix3.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 :
    rp=ap ==> generated_radix3_relation ap res] = 1%r.
proof.
move=> Hshape.
by conseq generated_radix3_lossless (generated_radix3_functional ap Hshape).
qed.
