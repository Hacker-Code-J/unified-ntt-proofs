(* Generated from one radix-2 block/composition template. Existing word-prefix
   and machine-arithmetic helpers are reused. Whole-stage correctness is
   composed below from the generated block contract; no whole-NTT claim. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 GenericSplit.
require import NTRUPlus768BasemulAlgebra NTRUPlus768NTTSchedule.
require import NTRUPlus768NTTRadix2_16Proof.
require NTRUPlus768NTTRadix2_16Algebra.
require import Radix2Step16Adapter.
import Ring.IntID IntOrder.
clone SplitRing as IntegerSplit with
  type R.t <- int,
  op R.zeror <- 0,
  op R.oner <- 1,
  op R.( + ) <- Int.( + ),
  op R.([-]) <- Int.([-]),
  op R.( * ) <- Int.( * ),
  op R.invr <- (fun (z : int) => z),
  pred R.unit <- (fun (z : int) => z = 1 \/ z = -1)
  proof R.addrA by exact Ring.IntID.addrA
  proof R.addrC by exact Ring.IntID.addrC
  proof R.add0r by exact Ring.IntID.add0r
  proof R.addNr by exact Ring.IntID.addNr
  proof R.oner_neq0 by exact Ring.IntID.oner_neq0
  proof R.mulrA by exact Ring.IntID.mulrA
  proof R.mulrC by exact Ring.IntID.mulrC
  proof R.mul1r by exact Ring.IntID.mul1r
  proof R.mulrDl by exact Ring.IntID.mulrDl
  proof R.mulVr by exact Ring.IntID.mulVr
  proof R.unitP by exact Ring.IntID.unitP
  proof R.unitout by exact Ring.IntID.unitout.


op generated_roots : int list = [2637; 3241; 3336; 2700; 3109; 937; 893; 387; 2854; 1713; 2352; 1058; 2663; 2118; 3011; 1181; 2260; 511; 2863; 2255; 3320; 200; 3441; 957].
op generated_exponents : int list = [4; 148; 76; 220; 28; 172; 100; 244; 52; 196; 124; 268; 20; 164; 92; 236; 44; 188; 116; 260; 68; 212; 140; 284].
op generated_twiddles : int list = [-455; 639; 502; 655; -699; 541; 95; -1577; -1241; 550; -44; 39; -820; -216; -121; -757; -348; 937; 893; 387; -603; 1713; -1105; 1058].
op generated_input_factors : int list = [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1].

lemma generated_schedule_certificate :
  generated_exponents = map zetas192_exp [24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40; 41; 42; 43; 44; 45; 46; 47] /\
  generated_twiddles = map zetas192_coeff [24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40; 41; 42; 43; 44; 45; 46; 47].
proof.
  by rewrite /generated_exponents /generated_twiddles /zetas192_exp
    /zetas192_coeff /zetas192_exponents /zetas192_coeffs /=.
qed.


op generated_pair (ap rp : W16.t Array768.t) (base k root : int) : bool =
  -1728 <= coeff rp.[base + k] <= 1728 /\
  -1728 <= coeff rp.[base + block + k] <= 1728 /\
  coeff rp.[base + k] %% q =
    (coeff ap.[base + k] + coeff ap.[base + block + k] * root) %% q /\
  coeff rp.[base + block + k] %% q =
    (coeff ap.[base + k] - coeff ap.[base + block + k] * root) %% q.

op generated_prefix (ap rp : W16.t Array768.t) (base upto root : int) : bool =
  forall k, 0 <= k < upto => generated_pair ap rp base k root.

op generated_block_input (ap : W16.t Array768.t) (base m : int) : bool =
  forall k, 0 <= k < block =>
    -m * q <= coeff ap.[base + k] < m * q /\
    -m * q <= coeff ap.[base + block + k] < m * q.

lemma generated_prefix_sound
    (ap : W16.t Array768.t) (base upto m root : int) (z : W16.t) :
  valid_base base => 0 <= upto <= block => 0 < m <= 5 =>
  generated_block_input ap base m => in_qrange z =>
  (coeff z * Rinv) %% q = root =>
  generated_prefix ap (radix2_16_prefix_spec ap base upto z) base upto root.
proof.
  move=> Hvalid Hupto Hm Hinput Hz Hroot k Hk.
  have [Hbase Hend] := valid_base_bounds base Hvalid.
  have Hkblock : 0 <= k < block by smt().
  have [Hlo Hhi] := Hinput k Hkblock.
  have Hpair := step16_pair_algebra m z ap.[base+k]
    ap.[base+block+k] root Hm Hlo Hhi Hz Hroot.
  have E0 : (radix2_16_prefix_spec ap base upto z).[base+k] =
    (radix2_16_pair z ap.[base+k] ap.[base+block+k]).`1.
  + rewrite /radix2_16_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_16_pair_at; smt().
  have E1 : (radix2_16_prefix_spec ap base upto z).[base+block+k] =
    (radix2_16_pair z ap.[base+k] ap.[base+block+k]).`2.
  + rewrite /radix2_16_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_16_pair_at; smt().
  by rewrite /generated_pair E0 E1.
qed.

lemma generated_prefix_residuals
    (ap rp : W16.t Array768.t) (base upto root k y : int) :
  generated_prefix ap rp base upto root => 0 <= k < upto =>
  (coeff ap.[base+k] + y * coeff ap.[base+block+k] - coeff rp.[base+k]) %% q =
    ((y-root) * coeff ap.[base+block+k]) %% q /\
  (coeff ap.[base+k] + y * coeff ap.[base+block+k] - coeff rp.[base+block+k]) %% q =
    ((y+root) * coeff ap.[base+block+k]) %% q.
proof.
  move=> Hprefix Hk.
  have [_ [_ [Hl Hh]]] := Hprefix k Hk.
  have [Hlow Hhigh] := IntegerSplit.radix2_remainders
    (coeff ap.[base+k]) (coeff ap.[base+block+k]) y root.
  move: Hlow Hhigh; rewrite /IntegerSplit.radix2_butterfly /= => Hlow Hhigh.
  split.
  + rewrite -modzBm Hl modzBm.
    have E : coeff ap.[base+k] + y * coeff ap.[base+block+k] -
      (coeff ap.[base+k] + coeff ap.[base+block+k] * root) =
      (y-root) * coeff ap.[base+block+k] by ring Hlow.
    by rewrite E.
  rewrite -modzBm Hh modzBm.
  have E : coeff ap.[base+k] + y * coeff ap.[base+block+k] -
    (coeff ap.[base+k] - coeff ap.[base+block+k] * root) =
    (y+root) * coeff ap.[base+block+k] by ring Hhigh.
  by rewrite E.
qed.

lemma generated_block_functional
    (rp0 : W16.t Array768.t) (base0 m root : int) (z0 : W16.t) :
  valid_base base0 => 0 < m <= 5 =>
  generated_block_input rp0 base0 m => in_qrange z0 =>
  (coeff z0 * Rinv) %% q = root =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_16_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root].
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  have [Hbase Hbound] := valid_base_bounds base0 Hvalid.
  proc.
  seq 3 :
    (rp = radix2_16_prefix_spec rp0 base0 0 z0 /\
     i = W64.of_int base0 /\
     stop = W64.of_int base0 + W64.of_int block /\
     zeta_0 = z0).
  + auto => />.
    rewrite radix2_16_prefix_zero 1:/# /block.
    smt().
  while (base0 <= W64.to_uint i <= base0 + block /\
         stop = W64.of_int base0 + W64.of_int block /\
         zeta_0 = z0 /\
         rp = radix2_16_prefix_spec rp0 base0 (W64.to_uint i - base0) z0 /\
         generated_prefix rp0 rp base0 (W64.to_uint i - base0) root); last first.
  + skip => &hr [Hrp [Hi [Hstop Hzeta]]].
    split.
    + split.
      - rewrite Hi W64.to_uintK_small 1:/#.
        smt(W64.to_uint_cmp).
      split; first exact Hstop.
      split; first exact Hzeta.
      split.
      - rewrite Hrp Hi W64.to_uintK_small 1:/#; smt().
      rewrite Hrp Hi W64.to_uintK_small 1:/#.
      apply (generated_prefix_sound rp0 base0 0 m root z0 Hvalid _ Hm Hinput Hz Hroot).
      by rewrite /block.
    move=> i1 rp1 Hexit [Hi1 [_ [_ [Hrp1 Hsem1]]]].
    rewrite W64.ultE /= Hstop
      (valid_base_stop_to_uint base0 Hvalid) in Hexit.
    have Hiend : W64.to_uint i1 = base0 + block by smt().
    rewrite /radix2_16_block_spec.
    smt().
  inline NTRUPlus768NTTRadix2_16.M.__mul_i16
         NTRUPlus768NTTRadix2_16.M.__montgomery_reduce
         NTRUPlus768NTTRadix2_16.M.__barrett_reduce.
  auto => /> &hr Hi Hrp Hsem Hloop.
  rewrite W64.ultE /= in Hloop.
  rewrite (valid_base_stop_to_uint base0 Hvalid) in Hloop.
  have Hidx : 0 <= W64.to_uint i{hr} - base0 < block by smt().
  have Hcurri : W64.to_uint i{hr} = base0 + (W64.to_uint i{hr} - base0)
    by smt().
  have Hget0 :
      (radix2_16_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr}] = rp0.[W64.to_uint i{hr}].
  + have Hcurr :
        (radix2_16_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + (W64.to_uint i{hr} - base0)].
    + apply radix2_16_prefix_curr0; smt().
    move: Hcurr.
    by rewrite -Hcurri.
  have Hget1 :
      (radix2_16_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr} + block] =
      rp0.[W64.to_uint i{hr} + block].
  + have Hcurr :
        (radix2_16_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + block + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + block + (W64.to_uint i{hr} - base0)].
    + apply radix2_16_prefix_curr1; smt().
    have Hcurri1 :
        W64.to_uint i{hr} + block =
        base0 + block + (W64.to_uint i{hr} - base0) by smt().
    move: Hcurr.
    by rewrite -Hcurri1.
  have Hnext : W64.to_uint (i{hr} + W64.one) - base0 =
      (W64.to_uint i{hr} - base0) + 1.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  have Haddr : W64.to_uint (i{hr} + W64.of_int block) =
      W64.to_uint i{hr} + block.
  + rewrite W64.to_uintD_small /= /block; smt(W64.to_uint_cmp).
  have Hspec_addr :
      base0 + block + (W64.to_uint i{hr} - base0) =
      W64.to_uint i{hr} + block by smt().
  have Hstep :
      (radix2_16_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[base0 + (W64.to_uint i{hr} - base0) <-
          (radix2_16_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`1]
        .[base0 + block + (W64.to_uint i{hr} - base0) <-
          (radix2_16_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`2] =
      radix2_16_prefix_spec rp0 base0
        ((W64.to_uint i{hr} - base0) + 1) z0.
  + apply radix2_16_prefix_step; smt().
  split.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  rewrite Hnext.
  have Hfinal : forall (a : W16.t Array768.t),
    a = radix2_16_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 =>
    a = radix2_16_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 /\
    generated_prefix rp0 a base0 ((W64.to_uint i{hr} - base0) + 1) root.
  + move=> a ->; split; first done.
    apply (generated_prefix_sound rp0 base0 ((W64.to_uint i{hr} - base0) + 1)
      m root z0 Hvalid _ Hm Hinput Hz Hroot); smt().
  apply Hfinal.
  rewrite -Hstep.
  rewrite /radix2_16_pair_at /radix2_16_pair /radix2_16_mul /block.
  rewrite Hget0 Haddr Hget1.
  rewrite -Hcurri Hspec_addr.
  rewrite !radix2_16_truncate_sigext_sub !radix2_16_truncate_sigext_add.
  rewrite /barrett_reduce /mul_i16 /montgomery_reduce.
  rewrite /=.
  apply Array768.set_set_swap.
  smt().
qed.

lemma generated_block_total
    (rp0 : W16.t Array768.t) (base0 m root : int) (z0 : W16.t) :
  valid_base base0 => 0 < m <= 5 =>
  generated_block_input rp0 base0 m => in_qrange z0 =>
  (coeff z0 * Rinv) %% q = root =>
  phoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_16_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root] = 1%r.
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  by conseq radix2_16_block_lossless
    (generated_block_functional rp0 base0 m root z0 Hvalid Hm Hinput Hz Hroot).
qed.

(* A processed prefix of blocks and the untouched suffix of the input. *)
op generated_progress (ap rp : W16.t Array768.t) (upto : int) : bool =
  (forall b, 0 <= b < upto =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b)) /\
  (forall j, 2 * block * upto <= j < 768 => rp.[j] = ap.[j]).

op generated_stage (ap rp : W16.t Array768.t) : bool =
  forall b, 0 <= b < 24 =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b).

lemma generated_progress_zero (ap : W16.t Array768.t) :
  generated_progress ap ap 0.
proof. rewrite /generated_progress; smt(). qed.

lemma generated_future_input
    (ap rp : W16.t Array768.t) (i m : int) :
  0 <= i < 24 =>
  generated_progress ap rp i =>
  generated_block_input ap (2 * block * i) m =>
  generated_block_input rp (2 * block * i) m.
proof.
  move=> Hi [_ Hsuffix] Hinput k Hk.
  have E0 := Hsuffix (2 * block * i + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  have E1 := Hsuffix (2 * block * i + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: (Hinput k Hk); rewrite /generated_block_input E0 E1.
  done.
qed.

lemma generated_progress_step
    (ap rp : W16.t Array768.t) (i m : int) (z : W16.t) :
  0 <= i < 24 => valid_base (2 * block * i) => 0 < m <= 5 =>
  generated_progress ap rp i =>
  generated_block_input rp (2 * block * i) m => in_qrange z =>
  (coeff z * Rinv) %% q = nth 0 generated_roots i =>
  generated_progress ap
    (radix2_16_block_spec rp (2 * block * i) z) (i + 1).
proof.
  move=> Hi Hvalid Hm [Hdone Hsuffix] Hinput Hz Hroot.
  have B : block = 16 by rewrite /block.
  have D : double_block = 2 * block by rewrite /double_block /block.
  have Hcurrent := generated_prefix_sound rp (2 * block * i) block m
    (nth 0 generated_roots i) z Hvalid _ Hm Hinput Hz Hroot;
    first by rewrite /block.
  split.
  + move=> b Hb k Hk.
    case (b = i) => Hbi.
    - rewrite Hbi.
      have E0 := Hsuffix (2 * block * i + k) _;
        first rewrite /block in Hk; rewrite /block; smt().
      have E1 := Hsuffix (2 * block * i + block + k) _;
        first rewrite /block in Hk; rewrite /block; smt().
      have Hpair := Hcurrent k Hk.
      move: Hpair; rewrite /generated_pair /radix2_16_block_spec E0 E1.
      done.
    have Hold : 0 <= b < i by smt().
    have E0 : (radix2_16_block_spec rp (2 * block * i) z)
      .[2 * block * b + k] = rp.[2 * block * b + k].
    - apply step16_block_spec_far;
        smt().
    have E1 : (radix2_16_block_spec rp (2 * block * i) z)
      .[2 * block * b + block + k] = rp.[2 * block * b + block + k].
    - apply step16_block_spec_far;
        smt().
    rewrite /generated_pair E0 E1.
    exact (Hdone b Hold k Hk).
  move=> j Hj.
  have E : (radix2_16_block_spec rp (2 * block * i) z).[j] = rp.[j].
  + apply step16_block_spec_far;
      smt().
  rewrite E; apply Hsuffix; smt().
qed.

lemma generated_progress_complete (ap rp : W16.t Array768.t) :
  generated_progress ap rp 24 => generated_stage ap rp.
proof. by move=> [Hdone _]. qed.

op generated_state_0 (ap : W16.t Array768.t) = ap.

lemma generated_state_progress_0 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_0 ap) 0.
proof. move=> _; exact (generated_progress_zero ap). qed.

lemma generated_input_block_0 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 0 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (0 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (0 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_0 : valid_base 0.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 0; smt().
qed.

lemma generated_twiddle_0 :
  in_qrange (W16.of_int (-455)) /\ (coeff (W16.of_int (-455)) * Rinv) %% q = 2637.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_0 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_0 ap) 0 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_0 ap) 0 1 _
    (generated_state_progress_0 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_0 ap Hinput)).
qed.

op generated_state_1 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_0 ap) 0 (W16.of_int (-455)).

lemma generated_state_progress_1 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_1 ap) 1.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hi : 0 <= 0 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 0).
  + rewrite /block /=; exact generated_valid_0.
  have Hcur : generated_block_input (generated_state_0 ap)
      (2 * block * 0) 1.
  + rewrite /block /=; exact (generated_state_input_0 ap Hinput).
  have Hr' : (coeff (W16.of_int (-455)) * Rinv) %% q = nth 0 generated_roots 0.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_0 ap) 0 1 (W16.of_int (-455))
    Hi Hv Hm (generated_state_progress_0 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_1.

qed.

lemma generated_state_call_0 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_0 ap /\ base = W64.of_int 0 /\ zeta_0 = (W16.of_int (-455)) ==>
    res = generated_state_1 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_0 ap) 0 1
    2637 (W16.of_int (-455)) generated_valid_0 Hm (generated_state_input_0 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_1 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 32 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (32 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (32 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_1 : valid_base 32.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 1; smt().
qed.

lemma generated_twiddle_1 :
  in_qrange (W16.of_int (639)) /\ (coeff (W16.of_int (639)) * Rinv) %% q = 3241.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_1 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_1 ap) 32 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_1 ap) 1 1 _
    (generated_state_progress_1 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_1 ap Hinput)).
qed.

op generated_state_2 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_1 ap) 32 (W16.of_int (639)).

lemma generated_state_progress_2 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_2 ap) 2.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hi : 0 <= 1 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 1).
  + rewrite /block /=; exact generated_valid_1.
  have Hcur : generated_block_input (generated_state_1 ap)
      (2 * block * 1) 1.
  + rewrite /block /=; exact (generated_state_input_1 ap Hinput).
  have Hr' : (coeff (W16.of_int (639)) * Rinv) %% q = nth 0 generated_roots 1.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_1 ap) 1 1 (W16.of_int (639))
    Hi Hv Hm (generated_state_progress_1 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_2.

qed.

lemma generated_state_call_1 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_1 ap /\ base = W64.of_int 32 /\ zeta_0 = (W16.of_int (639)) ==>
    res = generated_state_2 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_1 ap) 32 1
    3241 (W16.of_int (639)) generated_valid_1 Hm (generated_state_input_1 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_2 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 64 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (64 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (64 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_2 : valid_base 64.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 2; smt().
qed.

lemma generated_twiddle_2 :
  in_qrange (W16.of_int (502)) /\ (coeff (W16.of_int (502)) * Rinv) %% q = 3336.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_2 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_2 ap) 64 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_2 ap) 2 1 _
    (generated_state_progress_2 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_2 ap Hinput)).
qed.

op generated_state_3 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_2 ap) 64 (W16.of_int (502)).

lemma generated_state_progress_3 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_3 ap) 3.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hi : 0 <= 2 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 2).
  + rewrite /block /=; exact generated_valid_2.
  have Hcur : generated_block_input (generated_state_2 ap)
      (2 * block * 2) 1.
  + rewrite /block /=; exact (generated_state_input_2 ap Hinput).
  have Hr' : (coeff (W16.of_int (502)) * Rinv) %% q = nth 0 generated_roots 2.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_2 ap) 2 1 (W16.of_int (502))
    Hi Hv Hm (generated_state_progress_2 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_3.

qed.

lemma generated_state_call_2 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_2 ap /\ base = W64.of_int 64 /\ zeta_0 = (W16.of_int (502)) ==>
    res = generated_state_3 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_2 ap) 64 1
    3336 (W16.of_int (502)) generated_valid_2 Hm (generated_state_input_2 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_3 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 96 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (96 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (96 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_3 : valid_base 96.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 3; smt().
qed.

lemma generated_twiddle_3 :
  in_qrange (W16.of_int (655)) /\ (coeff (W16.of_int (655)) * Rinv) %% q = 2700.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_3 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_3 ap) 96 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_3 ap) 3 1 _
    (generated_state_progress_3 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_3 ap Hinput)).
qed.

op generated_state_4 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_3 ap) 96 (W16.of_int (655)).

lemma generated_state_progress_4 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_4 ap) 4.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hi : 0 <= 3 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 3).
  + rewrite /block /=; exact generated_valid_3.
  have Hcur : generated_block_input (generated_state_3 ap)
      (2 * block * 3) 1.
  + rewrite /block /=; exact (generated_state_input_3 ap Hinput).
  have Hr' : (coeff (W16.of_int (655)) * Rinv) %% q = nth 0 generated_roots 3.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_3 ap) 3 1 (W16.of_int (655))
    Hi Hv Hm (generated_state_progress_3 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_4.

qed.

lemma generated_state_call_3 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_3 ap /\ base = W64.of_int 96 /\ zeta_0 = (W16.of_int (655)) ==>
    res = generated_state_4 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_3 ap) 96 1
    2700 (W16.of_int (655)) generated_valid_3 Hm (generated_state_input_3 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_4 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 128 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (128 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (128 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_4 : valid_base 128.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 4; smt().
qed.

lemma generated_twiddle_4 :
  in_qrange (W16.of_int (-699)) /\ (coeff (W16.of_int (-699)) * Rinv) %% q = 3109.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_4 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_4 ap) 128 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_4 ap) 4 1 _
    (generated_state_progress_4 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_4 ap Hinput)).
qed.

op generated_state_5 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_4 ap) 128 (W16.of_int (-699)).

lemma generated_state_progress_5 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_5 ap) 5.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hi : 0 <= 4 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 4).
  + rewrite /block /=; exact generated_valid_4.
  have Hcur : generated_block_input (generated_state_4 ap)
      (2 * block * 4) 1.
  + rewrite /block /=; exact (generated_state_input_4 ap Hinput).
  have Hr' : (coeff (W16.of_int (-699)) * Rinv) %% q = nth 0 generated_roots 4.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_4 ap) 4 1 (W16.of_int (-699))
    Hi Hv Hm (generated_state_progress_4 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_5.

qed.

lemma generated_state_call_4 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_4 ap /\ base = W64.of_int 128 /\ zeta_0 = (W16.of_int (-699)) ==>
    res = generated_state_5 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_4 ap) 128 1
    3109 (W16.of_int (-699)) generated_valid_4 Hm (generated_state_input_4 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_5 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 160 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (160 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (160 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_5 : valid_base 160.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 5; smt().
qed.

lemma generated_twiddle_5 :
  in_qrange (W16.of_int (541)) /\ (coeff (W16.of_int (541)) * Rinv) %% q = 937.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_5 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_5 ap) 160 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_5 ap) 5 1 _
    (generated_state_progress_5 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_5 ap Hinput)).
qed.

op generated_state_6 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_5 ap) 160 (W16.of_int (541)).

lemma generated_state_progress_6 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_6 ap) 6.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hi : 0 <= 5 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 5).
  + rewrite /block /=; exact generated_valid_5.
  have Hcur : generated_block_input (generated_state_5 ap)
      (2 * block * 5) 1.
  + rewrite /block /=; exact (generated_state_input_5 ap Hinput).
  have Hr' : (coeff (W16.of_int (541)) * Rinv) %% q = nth 0 generated_roots 5.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_5 ap) 5 1 (W16.of_int (541))
    Hi Hv Hm (generated_state_progress_5 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_6.

qed.

lemma generated_state_call_5 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_5 ap /\ base = W64.of_int 160 /\ zeta_0 = (W16.of_int (541)) ==>
    res = generated_state_6 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_5 ap) 160 1
    937 (W16.of_int (541)) generated_valid_5 Hm (generated_state_input_5 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_6 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 192 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (192 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (192 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_6 : valid_base 192.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 6; smt().
qed.

lemma generated_twiddle_6 :
  in_qrange (W16.of_int (95)) /\ (coeff (W16.of_int (95)) * Rinv) %% q = 893.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_6 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_6 ap) 192 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_6 ap) 6 1 _
    (generated_state_progress_6 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_6 ap Hinput)).
qed.

op generated_state_7 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_6 ap) 192 (W16.of_int (95)).

lemma generated_state_progress_7 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_7 ap) 7.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hi : 0 <= 6 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 6).
  + rewrite /block /=; exact generated_valid_6.
  have Hcur : generated_block_input (generated_state_6 ap)
      (2 * block * 6) 1.
  + rewrite /block /=; exact (generated_state_input_6 ap Hinput).
  have Hr' : (coeff (W16.of_int (95)) * Rinv) %% q = nth 0 generated_roots 6.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_6 ap) 6 1 (W16.of_int (95))
    Hi Hv Hm (generated_state_progress_6 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_7.

qed.

lemma generated_state_call_6 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_6 ap /\ base = W64.of_int 192 /\ zeta_0 = (W16.of_int (95)) ==>
    res = generated_state_7 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_6 ap) 192 1
    893 (W16.of_int (95)) generated_valid_6 Hm (generated_state_input_6 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_7 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 224 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (224 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (224 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_7 : valid_base 224.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 7; smt().
qed.

lemma generated_twiddle_7 :
  in_qrange (W16.of_int (-1577)) /\ (coeff (W16.of_int (-1577)) * Rinv) %% q = 387.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_7 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_7 ap) 224 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_7 ap) 7 1 _
    (generated_state_progress_7 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_7 ap Hinput)).
qed.

op generated_state_8 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_7 ap) 224 (W16.of_int (-1577)).

lemma generated_state_progress_8 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_8 ap) 8.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hi : 0 <= 7 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 7).
  + rewrite /block /=; exact generated_valid_7.
  have Hcur : generated_block_input (generated_state_7 ap)
      (2 * block * 7) 1.
  + rewrite /block /=; exact (generated_state_input_7 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1577)) * Rinv) %% q = nth 0 generated_roots 7.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_7 ap) 7 1 (W16.of_int (-1577))
    Hi Hv Hm (generated_state_progress_7 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_8.

qed.

lemma generated_state_call_7 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_7 ap /\ base = W64.of_int 224 /\ zeta_0 = (W16.of_int (-1577)) ==>
    res = generated_state_8 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_7 ap) 224 1
    387 (W16.of_int (-1577)) generated_valid_7 Hm (generated_state_input_7 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_8 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 256 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (256 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (256 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_8 : valid_base 256.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 8; smt().
qed.

lemma generated_twiddle_8 :
  in_qrange (W16.of_int (-1241)) /\ (coeff (W16.of_int (-1241)) * Rinv) %% q = 2854.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_8 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_8 ap) 256 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_8 ap) 8 1 _
    (generated_state_progress_8 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_8 ap Hinput)).
qed.

op generated_state_9 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_8 ap) 256 (W16.of_int (-1241)).

lemma generated_state_progress_9 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_9 ap) 9.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hi : 0 <= 8 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 8).
  + rewrite /block /=; exact generated_valid_8.
  have Hcur : generated_block_input (generated_state_8 ap)
      (2 * block * 8) 1.
  + rewrite /block /=; exact (generated_state_input_8 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1241)) * Rinv) %% q = nth 0 generated_roots 8.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_8 ap) 8 1 (W16.of_int (-1241))
    Hi Hv Hm (generated_state_progress_8 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_9.

qed.

lemma generated_state_call_8 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_8 ap /\ base = W64.of_int 256 /\ zeta_0 = (W16.of_int (-1241)) ==>
    res = generated_state_9 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_8 ap) 256 1
    2854 (W16.of_int (-1241)) generated_valid_8 Hm (generated_state_input_8 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_9 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 288 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (288 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (288 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_9 : valid_base 288.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 9; smt().
qed.

lemma generated_twiddle_9 :
  in_qrange (W16.of_int (550)) /\ (coeff (W16.of_int (550)) * Rinv) %% q = 1713.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_9 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_9 ap) 288 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_9 ap) 9 1 _
    (generated_state_progress_9 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_9 ap Hinput)).
qed.

op generated_state_10 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_9 ap) 288 (W16.of_int (550)).

lemma generated_state_progress_10 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_10 ap) 10.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hi : 0 <= 9 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 9).
  + rewrite /block /=; exact generated_valid_9.
  have Hcur : generated_block_input (generated_state_9 ap)
      (2 * block * 9) 1.
  + rewrite /block /=; exact (generated_state_input_9 ap Hinput).
  have Hr' : (coeff (W16.of_int (550)) * Rinv) %% q = nth 0 generated_roots 9.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_9 ap) 9 1 (W16.of_int (550))
    Hi Hv Hm (generated_state_progress_9 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_10.

qed.

lemma generated_state_call_9 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_9 ap /\ base = W64.of_int 288 /\ zeta_0 = (W16.of_int (550)) ==>
    res = generated_state_10 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_9 ap) 288 1
    1713 (W16.of_int (550)) generated_valid_9 Hm (generated_state_input_9 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_10 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 320 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (320 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (320 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_10 : valid_base 320.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 10; smt().
qed.

lemma generated_twiddle_10 :
  in_qrange (W16.of_int (-44)) /\ (coeff (W16.of_int (-44)) * Rinv) %% q = 2352.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_10 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_10 ap) 320 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_10 ap) 10 1 _
    (generated_state_progress_10 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_10 ap Hinput)).
qed.

op generated_state_11 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_10 ap) 320 (W16.of_int (-44)).

lemma generated_state_progress_11 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_11 ap) 11.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hi : 0 <= 10 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 10).
  + rewrite /block /=; exact generated_valid_10.
  have Hcur : generated_block_input (generated_state_10 ap)
      (2 * block * 10) 1.
  + rewrite /block /=; exact (generated_state_input_10 ap Hinput).
  have Hr' : (coeff (W16.of_int (-44)) * Rinv) %% q = nth 0 generated_roots 10.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_10 ap) 10 1 (W16.of_int (-44))
    Hi Hv Hm (generated_state_progress_10 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_11.

qed.

lemma generated_state_call_10 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_10 ap /\ base = W64.of_int 320 /\ zeta_0 = (W16.of_int (-44)) ==>
    res = generated_state_11 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_10 ap) 320 1
    2352 (W16.of_int (-44)) generated_valid_10 Hm (generated_state_input_10 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_11 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 352 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (352 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (352 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_11 : valid_base 352.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 11; smt().
qed.

lemma generated_twiddle_11 :
  in_qrange (W16.of_int (39)) /\ (coeff (W16.of_int (39)) * Rinv) %% q = 1058.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_11 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_11 ap) 352 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_11 ap) 11 1 _
    (generated_state_progress_11 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_11 ap Hinput)).
qed.

op generated_state_12 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_11 ap) 352 (W16.of_int (39)).

lemma generated_state_progress_12 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_12 ap) 12.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hi : 0 <= 11 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 11).
  + rewrite /block /=; exact generated_valid_11.
  have Hcur : generated_block_input (generated_state_11 ap)
      (2 * block * 11) 1.
  + rewrite /block /=; exact (generated_state_input_11 ap Hinput).
  have Hr' : (coeff (W16.of_int (39)) * Rinv) %% q = nth 0 generated_roots 11.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_11 ap) 11 1 (W16.of_int (39))
    Hi Hv Hm (generated_state_progress_11 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_12.

qed.

lemma generated_state_call_11 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_11 ap /\ base = W64.of_int 352 /\ zeta_0 = (W16.of_int (39)) ==>
    res = generated_state_12 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_11 ap) 352 1
    1058 (W16.of_int (39)) generated_valid_11 Hm (generated_state_input_11 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_12 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 384 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (384 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (384 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_12 : valid_base 384.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 12; smt().
qed.

lemma generated_twiddle_12 :
  in_qrange (W16.of_int (-820)) /\ (coeff (W16.of_int (-820)) * Rinv) %% q = 2663.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_12 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_12 ap) 384 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_12 ap) 12 1 _
    (generated_state_progress_12 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_12 ap Hinput)).
qed.

op generated_state_13 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_12 ap) 384 (W16.of_int (-820)).

lemma generated_state_progress_13 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_13 ap) 13.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_12.
  have Hi : 0 <= 12 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 12).
  + rewrite /block /=; exact generated_valid_12.
  have Hcur : generated_block_input (generated_state_12 ap)
      (2 * block * 12) 1.
  + rewrite /block /=; exact (generated_state_input_12 ap Hinput).
  have Hr' : (coeff (W16.of_int (-820)) * Rinv) %% q = nth 0 generated_roots 12.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_12 ap) 12 1 (W16.of_int (-820))
    Hi Hv Hm (generated_state_progress_12 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_13.

qed.

lemma generated_state_call_12 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_12 ap /\ base = W64.of_int 384 /\ zeta_0 = (W16.of_int (-820)) ==>
    res = generated_state_13 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_12.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_12 ap) 384 1
    2663 (W16.of_int (-820)) generated_valid_12 Hm (generated_state_input_12 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_13 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 416 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (416 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (416 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_13 : valid_base 416.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 13; smt().
qed.

lemma generated_twiddle_13 :
  in_qrange (W16.of_int (-216)) /\ (coeff (W16.of_int (-216)) * Rinv) %% q = 2118.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_13 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_13 ap) 416 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_13 ap) 13 1 _
    (generated_state_progress_13 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_13 ap Hinput)).
qed.

op generated_state_14 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_13 ap) 416 (W16.of_int (-216)).

lemma generated_state_progress_14 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_14 ap) 14.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_13.
  have Hi : 0 <= 13 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 13).
  + rewrite /block /=; exact generated_valid_13.
  have Hcur : generated_block_input (generated_state_13 ap)
      (2 * block * 13) 1.
  + rewrite /block /=; exact (generated_state_input_13 ap Hinput).
  have Hr' : (coeff (W16.of_int (-216)) * Rinv) %% q = nth 0 generated_roots 13.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_13 ap) 13 1 (W16.of_int (-216))
    Hi Hv Hm (generated_state_progress_13 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_14.

qed.

lemma generated_state_call_13 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_13 ap /\ base = W64.of_int 416 /\ zeta_0 = (W16.of_int (-216)) ==>
    res = generated_state_14 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_13.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_13 ap) 416 1
    2118 (W16.of_int (-216)) generated_valid_13 Hm (generated_state_input_13 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_14 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 448 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (448 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (448 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_14 : valid_base 448.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 14; smt().
qed.

lemma generated_twiddle_14 :
  in_qrange (W16.of_int (-121)) /\ (coeff (W16.of_int (-121)) * Rinv) %% q = 3011.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_14 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_14 ap) 448 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_14 ap) 14 1 _
    (generated_state_progress_14 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_14 ap Hinput)).
qed.

op generated_state_15 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_14 ap) 448 (W16.of_int (-121)).

lemma generated_state_progress_15 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_15 ap) 15.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_14.
  have Hi : 0 <= 14 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 14).
  + rewrite /block /=; exact generated_valid_14.
  have Hcur : generated_block_input (generated_state_14 ap)
      (2 * block * 14) 1.
  + rewrite /block /=; exact (generated_state_input_14 ap Hinput).
  have Hr' : (coeff (W16.of_int (-121)) * Rinv) %% q = nth 0 generated_roots 14.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_14 ap) 14 1 (W16.of_int (-121))
    Hi Hv Hm (generated_state_progress_14 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_15.

qed.

lemma generated_state_call_14 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_14 ap /\ base = W64.of_int 448 /\ zeta_0 = (W16.of_int (-121)) ==>
    res = generated_state_15 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_14.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_14 ap) 448 1
    3011 (W16.of_int (-121)) generated_valid_14 Hm (generated_state_input_14 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_15 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 480 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (480 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (480 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_15 : valid_base 480.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 15; smt().
qed.

lemma generated_twiddle_15 :
  in_qrange (W16.of_int (-757)) /\ (coeff (W16.of_int (-757)) * Rinv) %% q = 1181.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_15 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_15 ap) 480 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_15 ap) 15 1 _
    (generated_state_progress_15 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_15 ap Hinput)).
qed.

op generated_state_16 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_15 ap) 480 (W16.of_int (-757)).

lemma generated_state_progress_16 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_16 ap) 16.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_15.
  have Hi : 0 <= 15 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 15).
  + rewrite /block /=; exact generated_valid_15.
  have Hcur : generated_block_input (generated_state_15 ap)
      (2 * block * 15) 1.
  + rewrite /block /=; exact (generated_state_input_15 ap Hinput).
  have Hr' : (coeff (W16.of_int (-757)) * Rinv) %% q = nth 0 generated_roots 15.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_15 ap) 15 1 (W16.of_int (-757))
    Hi Hv Hm (generated_state_progress_15 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_16.

qed.

lemma generated_state_call_15 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_15 ap /\ base = W64.of_int 480 /\ zeta_0 = (W16.of_int (-757)) ==>
    res = generated_state_16 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_15.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_15 ap) 480 1
    1181 (W16.of_int (-757)) generated_valid_15 Hm (generated_state_input_15 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_16 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 512 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (512 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (512 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_16 : valid_base 512.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 16; smt().
qed.

lemma generated_twiddle_16 :
  in_qrange (W16.of_int (-348)) /\ (coeff (W16.of_int (-348)) * Rinv) %% q = 2260.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_16 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_16 ap) 512 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_16 ap) 16 1 _
    (generated_state_progress_16 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_16 ap Hinput)).
qed.

op generated_state_17 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_16 ap) 512 (W16.of_int (-348)).

lemma generated_state_progress_17 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_17 ap) 17.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_16.
  have Hi : 0 <= 16 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 16).
  + rewrite /block /=; exact generated_valid_16.
  have Hcur : generated_block_input (generated_state_16 ap)
      (2 * block * 16) 1.
  + rewrite /block /=; exact (generated_state_input_16 ap Hinput).
  have Hr' : (coeff (W16.of_int (-348)) * Rinv) %% q = nth 0 generated_roots 16.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_16 ap) 16 1 (W16.of_int (-348))
    Hi Hv Hm (generated_state_progress_16 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_17.

qed.

lemma generated_state_call_16 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_16 ap /\ base = W64.of_int 512 /\ zeta_0 = (W16.of_int (-348)) ==>
    res = generated_state_17 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_16.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_16 ap) 512 1
    2260 (W16.of_int (-348)) generated_valid_16 Hm (generated_state_input_16 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_17 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 544 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (544 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (544 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_17 : valid_base 544.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 17; smt().
qed.

lemma generated_twiddle_17 :
  in_qrange (W16.of_int (937)) /\ (coeff (W16.of_int (937)) * Rinv) %% q = 511.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_17 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_17 ap) 544 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_17 ap) 17 1 _
    (generated_state_progress_17 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_17 ap Hinput)).
qed.

op generated_state_18 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_17 ap) 544 (W16.of_int (937)).

lemma generated_state_progress_18 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_18 ap) 18.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_17.
  have Hi : 0 <= 17 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 17).
  + rewrite /block /=; exact generated_valid_17.
  have Hcur : generated_block_input (generated_state_17 ap)
      (2 * block * 17) 1.
  + rewrite /block /=; exact (generated_state_input_17 ap Hinput).
  have Hr' : (coeff (W16.of_int (937)) * Rinv) %% q = nth 0 generated_roots 17.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_17 ap) 17 1 (W16.of_int (937))
    Hi Hv Hm (generated_state_progress_17 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_18.

qed.

lemma generated_state_call_17 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_17 ap /\ base = W64.of_int 544 /\ zeta_0 = (W16.of_int (937)) ==>
    res = generated_state_18 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_17.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_17 ap) 544 1
    511 (W16.of_int (937)) generated_valid_17 Hm (generated_state_input_17 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_18 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 576 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (576 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (576 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_18 : valid_base 576.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 18; smt().
qed.

lemma generated_twiddle_18 :
  in_qrange (W16.of_int (893)) /\ (coeff (W16.of_int (893)) * Rinv) %% q = 2863.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_18 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_18 ap) 576 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_18 ap) 18 1 _
    (generated_state_progress_18 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_18 ap Hinput)).
qed.

op generated_state_19 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_18 ap) 576 (W16.of_int (893)).

lemma generated_state_progress_19 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_19 ap) 19.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_18.
  have Hi : 0 <= 18 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 18).
  + rewrite /block /=; exact generated_valid_18.
  have Hcur : generated_block_input (generated_state_18 ap)
      (2 * block * 18) 1.
  + rewrite /block /=; exact (generated_state_input_18 ap Hinput).
  have Hr' : (coeff (W16.of_int (893)) * Rinv) %% q = nth 0 generated_roots 18.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_18 ap) 18 1 (W16.of_int (893))
    Hi Hv Hm (generated_state_progress_18 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_19.

qed.

lemma generated_state_call_18 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_18 ap /\ base = W64.of_int 576 /\ zeta_0 = (W16.of_int (893)) ==>
    res = generated_state_19 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_18.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_18 ap) 576 1
    2863 (W16.of_int (893)) generated_valid_18 Hm (generated_state_input_18 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_19 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 608 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (608 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (608 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_19 : valid_base 608.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 19; smt().
qed.

lemma generated_twiddle_19 :
  in_qrange (W16.of_int (387)) /\ (coeff (W16.of_int (387)) * Rinv) %% q = 2255.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_19 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_19 ap) 608 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_19 ap) 19 1 _
    (generated_state_progress_19 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_19 ap Hinput)).
qed.

op generated_state_20 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_19 ap) 608 (W16.of_int (387)).

lemma generated_state_progress_20 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_20 ap) 20.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_19.
  have Hi : 0 <= 19 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 19).
  + rewrite /block /=; exact generated_valid_19.
  have Hcur : generated_block_input (generated_state_19 ap)
      (2 * block * 19) 1.
  + rewrite /block /=; exact (generated_state_input_19 ap Hinput).
  have Hr' : (coeff (W16.of_int (387)) * Rinv) %% q = nth 0 generated_roots 19.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_19 ap) 19 1 (W16.of_int (387))
    Hi Hv Hm (generated_state_progress_19 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_20.

qed.

lemma generated_state_call_19 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_19 ap /\ base = W64.of_int 608 /\ zeta_0 = (W16.of_int (387)) ==>
    res = generated_state_20 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_19.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_19 ap) 608 1
    2255 (W16.of_int (387)) generated_valid_19 Hm (generated_state_input_19 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_20 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 640 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (640 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (640 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_20 : valid_base 640.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 20; smt().
qed.

lemma generated_twiddle_20 :
  in_qrange (W16.of_int (-603)) /\ (coeff (W16.of_int (-603)) * Rinv) %% q = 3320.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_20 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_20 ap) 640 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_20 ap) 20 1 _
    (generated_state_progress_20 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_20 ap Hinput)).
qed.

op generated_state_21 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_20 ap) 640 (W16.of_int (-603)).

lemma generated_state_progress_21 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_21 ap) 21.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_20.
  have Hi : 0 <= 20 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 20).
  + rewrite /block /=; exact generated_valid_20.
  have Hcur : generated_block_input (generated_state_20 ap)
      (2 * block * 20) 1.
  + rewrite /block /=; exact (generated_state_input_20 ap Hinput).
  have Hr' : (coeff (W16.of_int (-603)) * Rinv) %% q = nth 0 generated_roots 20.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_20 ap) 20 1 (W16.of_int (-603))
    Hi Hv Hm (generated_state_progress_20 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_21.

qed.

lemma generated_state_call_20 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_20 ap /\ base = W64.of_int 640 /\ zeta_0 = (W16.of_int (-603)) ==>
    res = generated_state_21 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_20.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_20 ap) 640 1
    3320 (W16.of_int (-603)) generated_valid_20 Hm (generated_state_input_20 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_21 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 672 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (672 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (672 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_21 : valid_base 672.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 21; smt().
qed.

lemma generated_twiddle_21 :
  in_qrange (W16.of_int (1713)) /\ (coeff (W16.of_int (1713)) * Rinv) %% q = 200.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_21 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_21 ap) 672 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_21 ap) 21 1 _
    (generated_state_progress_21 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_21 ap Hinput)).
qed.

op generated_state_22 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_21 ap) 672 (W16.of_int (1713)).

lemma generated_state_progress_22 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_22 ap) 22.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_21.
  have Hi : 0 <= 21 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 21).
  + rewrite /block /=; exact generated_valid_21.
  have Hcur : generated_block_input (generated_state_21 ap)
      (2 * block * 21) 1.
  + rewrite /block /=; exact (generated_state_input_21 ap Hinput).
  have Hr' : (coeff (W16.of_int (1713)) * Rinv) %% q = nth 0 generated_roots 21.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_21 ap) 21 1 (W16.of_int (1713))
    Hi Hv Hm (generated_state_progress_21 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_22.

qed.

lemma generated_state_call_21 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_21 ap /\ base = W64.of_int 672 /\ zeta_0 = (W16.of_int (1713)) ==>
    res = generated_state_22 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_21.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_21 ap) 672 1
    200 (W16.of_int (1713)) generated_valid_21 Hm (generated_state_input_21 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_22 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 704 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (704 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (704 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_22 : valid_base 704.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 22; smt().
qed.

lemma generated_twiddle_22 :
  in_qrange (W16.of_int (-1105)) /\ (coeff (W16.of_int (-1105)) * Rinv) %% q = 3441.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_22 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_22 ap) 704 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_22 ap) 22 1 _
    (generated_state_progress_22 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_22 ap Hinput)).
qed.

op generated_state_23 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_22 ap) 704 (W16.of_int (-1105)).

lemma generated_state_progress_23 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_23 ap) 23.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_22.
  have Hi : 0 <= 22 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 22).
  + rewrite /block /=; exact generated_valid_22.
  have Hcur : generated_block_input (generated_state_22 ap)
      (2 * block * 22) 1.
  + rewrite /block /=; exact (generated_state_input_22 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1105)) * Rinv) %% q = nth 0 generated_roots 22.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_22 ap) 22 1 (W16.of_int (-1105))
    Hi Hv Hm (generated_state_progress_22 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_23.

qed.

lemma generated_state_call_22 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_22 ap /\ base = W64.of_int 704 /\ zeta_0 = (W16.of_int (-1105)) ==>
    res = generated_state_23 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_22.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_22 ap) 704 1
    3441 (W16.of_int (-1105)) generated_valid_22 Hm (generated_state_input_22 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_23 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input ap 736 1.
proof.
  rewrite /NTRUPlus768NTTRadix2_16Algebra.centered_input_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (736 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (736 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_23 : valid_base 736.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 23; smt().
qed.

lemma generated_twiddle_23 :
  in_qrange (W16.of_int (1058)) /\ (coeff (W16.of_int (1058)) * Rinv) %% q = 957.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_23 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_block_input (generated_state_23 ap) 736 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_23 ap) 23 1 _
    (generated_state_progress_23 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_23 ap Hinput)).
qed.

op generated_state_24 (ap : W16.t Array768.t) =
  radix2_16_block_spec (generated_state_23 ap) 736 (W16.of_int (1058)).

lemma generated_state_progress_24 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap => generated_progress ap (generated_state_24 ap) 24.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_23.
  have Hi : 0 <= 23 < 24 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 23).
  + rewrite /block /=; exact generated_valid_23.
  have Hcur : generated_block_input (generated_state_23 ap)
      (2 * block * 23) 1.
  + rewrite /block /=; exact (generated_state_input_23 ap Hinput).
  have Hr' : (coeff (W16.of_int (1058)) * Rinv) %% q = nth 0 generated_roots 23.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_23 ap) 23 1 (W16.of_int (1058))
    Hi Hv Hm (generated_state_progress_23 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_24.

qed.

lemma generated_state_call_23 (ap : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape ap =>
  hoare [NTRUPlus768NTTRadix2_16.M.__radix2_16_block :
    rp = generated_state_23 ap /\ base = W64.of_int 736 /\ zeta_0 = (W16.of_int (1058)) ==>
    res = generated_state_24 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_23.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_23 ap) 736 1
    957 (W16.of_int (1058)) generated_valid_23 Hm (generated_state_input_23 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_stage_functional (rp0 : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape rp0 =>
  hoare [NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 : rp = rp0 ==> generated_stage rp0 res].
proof.
  move=> Hinput.
  have Hrun : hoare [NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 : rp = rp0 ==> res = generated_state_24 rp0].
  + proc.
    seq 1 : (rp = rp0); first by auto.
    call (generated_state_call_23 rp0 Hinput).
    call (generated_state_call_22 rp0 Hinput).
    call (generated_state_call_21 rp0 Hinput).
    call (generated_state_call_20 rp0 Hinput).
    call (generated_state_call_19 rp0 Hinput).
    call (generated_state_call_18 rp0 Hinput).
    call (generated_state_call_17 rp0 Hinput).
    call (generated_state_call_16 rp0 Hinput).
    call (generated_state_call_15 rp0 Hinput).
    call (generated_state_call_14 rp0 Hinput).
    call (generated_state_call_13 rp0 Hinput).
    call (generated_state_call_12 rp0 Hinput).
    call (generated_state_call_11 rp0 Hinput).
    call (generated_state_call_10 rp0 Hinput).
    call (generated_state_call_9 rp0 Hinput).
    call (generated_state_call_8 rp0 Hinput).
    call (generated_state_call_7 rp0 Hinput).
    call (generated_state_call_6 rp0 Hinput).
    call (generated_state_call_5 rp0 Hinput).
    call (generated_state_call_4 rp0 Hinput).
    call (generated_state_call_3 rp0 Hinput).
    call (generated_state_call_2 rp0 Hinput).
    call (generated_state_call_1 rp0 Hinput).
    call (generated_state_call_0 rp0 Hinput).
    auto => />; by rewrite /generated_state_0.
  conseq Hrun => />.
  apply generated_progress_complete.
  exact (generated_state_progress_24 rp0 Hinput).
qed.

lemma generated_stage_lossless : islossless NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16.
proof.
  proc.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  call radix2_16_block_lossless.
  auto.
qed.

lemma generated_stage_total (rp0 : W16.t Array768.t) :
  NTRUPlus768NTTRadix2_16Algebra.centered_input_shape rp0 =>
  phoare [NTRUPlus768NTTRadix2_16.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 : rp = rp0 ==> generated_stage rp0 res] = 1%r.
proof.
  move=> Hinput.
  by conseq generated_stage_lossless (generated_stage_functional rp0 Hinput).
qed.
