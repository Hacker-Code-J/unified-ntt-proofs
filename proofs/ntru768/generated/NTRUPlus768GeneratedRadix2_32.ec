(* Generated from one radix-2 block/composition template. Existing word-prefix
   and machine-arithmetic helpers are reused. Whole-stage correctness is
   composed below from the generated block contract; no whole-NTT claim. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 GenericSplit.
require import NTRUPlus768BasemulAlgebra NTRUPlus768NTTSchedule.
require import NTRUPlus768NTTRadix2_32Proof NTRUPlus768NTTRadix2_32Algebra.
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


op generated_roots : int list = [1742; 813; 109; 2339; 624; 704; 1262; 1867; 1611; 222; 1484; 256].
op generated_exponents : int list = [8; 152; 56; 200; 104; 248; 40; 184; 88; 232; 136; 280].
op generated_twiddles : int list = [-256; 1484; 1262; -1590; 1611; 222; 1164; -1346; 1716; -1521; -357; 395].
op generated_input_factors : int list = [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1].

lemma generated_schedule_certificate :
  generated_exponents = map zetas192_exp [12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23] /\
  generated_twiddles = map zetas192_coeff [12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23].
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
  generated_prefix ap (radix2_32_prefix_spec ap base upto z) base upto root.
proof.
  move=> Hvalid Hupto Hm Hinput Hz Hroot k Hk.
  have [Hbase Hend] := valid_base_bounds base Hvalid.
  have Hkblock : 0 <= k < block by smt().
  have [Hlo Hhi] := Hinput k Hkblock.
  have Hpair := radix2_32_pair_algebra m z ap.[base+k]
    ap.[base+block+k] root Hm Hlo Hhi Hz Hroot.
  have E0 : (radix2_32_prefix_spec ap base upto z).[base+k] =
    (radix2_32_pair z ap.[base+k] ap.[base+block+k]).`1.
  + rewrite /radix2_32_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_32_pair_at; smt().
  have E1 : (radix2_32_prefix_spec ap base upto z).[base+block+k] =
    (radix2_32_pair z ap.[base+k] ap.[base+block+k]).`2.
  + rewrite /radix2_32_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_32_pair_at; smt().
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
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_32_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root].
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  have [Hbase Hbound] := valid_base_bounds base0 Hvalid.
  proc.
  seq 3 :
    (rp = radix2_32_prefix_spec rp0 base0 0 z0 /\
     i = W64.of_int base0 /\
     stop = W64.of_int base0 + W64.of_int block /\
     zeta_0 = z0).
  + auto => />.
    rewrite radix2_32_prefix_zero 1:/# /block.
    smt().
  while (base0 <= W64.to_uint i <= base0 + block /\
         stop = W64.of_int base0 + W64.of_int block /\
         zeta_0 = z0 /\
         rp = radix2_32_prefix_spec rp0 base0 (W64.to_uint i - base0) z0 /\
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
    rewrite /radix2_32_block_spec.
    smt().
  inline NTRUPlus768NTTRadix2_32.M.__mul_i16
         NTRUPlus768NTTRadix2_32.M.__montgomery_reduce
         NTRUPlus768NTTRadix2_32.M.__barrett_reduce.
  auto => /> &hr Hi Hrp Hsem Hloop.
  rewrite W64.ultE /= in Hloop.
  rewrite (valid_base_stop_to_uint base0 Hvalid) in Hloop.
  have Hidx : 0 <= W64.to_uint i{hr} - base0 < block by smt().
  have Hcurri : W64.to_uint i{hr} = base0 + (W64.to_uint i{hr} - base0)
    by smt().
  have Hget0 :
      (radix2_32_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr}] = rp0.[W64.to_uint i{hr}].
  + have Hcurr :
        (radix2_32_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + (W64.to_uint i{hr} - base0)].
    + apply radix2_32_prefix_curr0; smt().
    move: Hcurr.
    by rewrite -Hcurri.
  have Hget1 :
      (radix2_32_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr} + block] =
      rp0.[W64.to_uint i{hr} + block].
  + have Hcurr :
        (radix2_32_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + block + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + block + (W64.to_uint i{hr} - base0)].
    + apply radix2_32_prefix_curr1; smt().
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
      (radix2_32_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[base0 + (W64.to_uint i{hr} - base0) <-
          (radix2_32_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`1]
        .[base0 + block + (W64.to_uint i{hr} - base0) <-
          (radix2_32_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`2] =
      radix2_32_prefix_spec rp0 base0
        ((W64.to_uint i{hr} - base0) + 1) z0.
  + apply radix2_32_prefix_step; smt().
  split.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  rewrite Hnext.
  have Hfinal : forall (a : W16.t Array768.t),
    a = radix2_32_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 =>
    a = radix2_32_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 /\
    generated_prefix rp0 a base0 ((W64.to_uint i{hr} - base0) + 1) root.
  + move=> a ->; split; first done.
    apply (generated_prefix_sound rp0 base0 ((W64.to_uint i{hr} - base0) + 1)
      m root z0 Hvalid _ Hm Hinput Hz Hroot); smt().
  apply Hfinal.
  rewrite -Hstep.
  rewrite /radix2_32_pair_at /radix2_32_pair /radix2_32_mul /block.
  rewrite Hget0 Haddr Hget1.
  rewrite -Hcurri Hspec_addr.
  rewrite !radix2_32_truncate_sigext_sub !radix2_32_truncate_sigext_add.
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
  phoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_32_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root] = 1%r.
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  by conseq radix2_32_block_lossless
    (generated_block_functional rp0 base0 m root z0 Hvalid Hm Hinput Hz Hroot).
qed.

(* A processed prefix of blocks and the untouched suffix of the input. *)
op generated_progress (ap rp : W16.t Array768.t) (upto : int) : bool =
  (forall b, 0 <= b < upto =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b)) /\
  (forall j, 2 * block * upto <= j < 768 => rp.[j] = ap.[j]).

op generated_stage (ap rp : W16.t Array768.t) : bool =
  forall b, 0 <= b < 12 =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b).

lemma generated_progress_zero (ap : W16.t Array768.t) :
  generated_progress ap ap 0.
proof. rewrite /generated_progress; smt(). qed.

lemma generated_future_input
    (ap rp : W16.t Array768.t) (i m : int) :
  0 <= i < 12 =>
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
  0 <= i < 12 => valid_base (2 * block * i) => 0 < m <= 5 =>
  generated_progress ap rp i =>
  generated_block_input rp (2 * block * i) m => in_qrange z =>
  (coeff z * Rinv) %% q = nth 0 generated_roots i =>
  generated_progress ap
    (radix2_32_block_spec rp (2 * block * i) z) (i + 1).
proof.
  move=> Hi Hvalid Hm [Hdone Hsuffix] Hinput Hz Hroot.
  have B : block = 32 by rewrite /block.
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
      move: Hpair; rewrite /generated_pair /radix2_32_block_spec E0 E1.
      done.
    have Hold : 0 <= b < i by smt().
    have E0 : (radix2_32_block_spec rp (2 * block * i) z)
      .[2 * block * b + k] = rp.[2 * block * b + k].
    - apply radix2_32_block_spec_far;
        smt().
    have E1 : (radix2_32_block_spec rp (2 * block * i) z)
      .[2 * block * b + block + k] = rp.[2 * block * b + block + k].
    - apply radix2_32_block_spec_far;
        smt().
    rewrite /generated_pair E0 E1.
    exact (Hdone b Hold k Hk).
  move=> j Hj.
  have E : (radix2_32_block_spec rp (2 * block * i) z).[j] = rp.[j].
  + apply radix2_32_block_spec_far;
      smt().
  rewrite E; apply Hsuffix; smt().
qed.

lemma generated_progress_complete (ap rp : W16.t Array768.t) :
  generated_progress ap rp 12 => generated_stage ap rp.
proof. by move=> [Hdone _]. qed.

op generated_state_0 (ap : W16.t Array768.t) = ap.

lemma generated_state_progress_0 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_0 ap) 0.
proof. move=> _; exact (generated_progress_zero ap). qed.

lemma generated_input_block_0 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 0 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (0 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (0 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_0 : valid_base 0.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 0; smt().
qed.

lemma generated_twiddle_0 :
  in_qrange (W16.of_int (-256)) /\ (coeff (W16.of_int (-256)) * Rinv) %% q = 1742.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_0 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_0 ap) 0 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_0 ap) 0 1 _
    (generated_state_progress_0 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_0 ap Hinput)).
qed.

op generated_state_1 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_0 ap) 0 (W16.of_int (-256)).

lemma generated_state_progress_1 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_1 ap) 1.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hi : 0 <= 0 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 0).
  + rewrite /block /=; exact generated_valid_0.
  have Hcur : generated_block_input (generated_state_0 ap)
      (2 * block * 0) 1.
  + rewrite /block /=; exact (generated_state_input_0 ap Hinput).
  have Hr' : (coeff (W16.of_int (-256)) * Rinv) %% q = nth 0 generated_roots 0.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_0 ap) 0 1 (W16.of_int (-256))
    Hi Hv Hm (generated_state_progress_0 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_1.

qed.

lemma generated_state_call_0 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_0 ap /\ base = W64.of_int 0 /\ zeta_0 = (W16.of_int (-256)) ==>
    res = generated_state_1 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_0 ap) 0 1
    1742 (W16.of_int (-256)) generated_valid_0 Hm (generated_state_input_0 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_1 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 64 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (64 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (64 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_1 : valid_base 64.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 1; smt().
qed.

lemma generated_twiddle_1 :
  in_qrange (W16.of_int (1484)) /\ (coeff (W16.of_int (1484)) * Rinv) %% q = 813.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_1 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_1 ap) 64 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_1 ap) 1 1 _
    (generated_state_progress_1 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_1 ap Hinput)).
qed.

op generated_state_2 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_1 ap) 64 (W16.of_int (1484)).

lemma generated_state_progress_2 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_2 ap) 2.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hi : 0 <= 1 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 1).
  + rewrite /block /=; exact generated_valid_1.
  have Hcur : generated_block_input (generated_state_1 ap)
      (2 * block * 1) 1.
  + rewrite /block /=; exact (generated_state_input_1 ap Hinput).
  have Hr' : (coeff (W16.of_int (1484)) * Rinv) %% q = nth 0 generated_roots 1.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_1 ap) 1 1 (W16.of_int (1484))
    Hi Hv Hm (generated_state_progress_1 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_2.

qed.

lemma generated_state_call_1 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_1 ap /\ base = W64.of_int 64 /\ zeta_0 = (W16.of_int (1484)) ==>
    res = generated_state_2 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_1 ap) 64 1
    813 (W16.of_int (1484)) generated_valid_1 Hm (generated_state_input_1 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_2 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 128 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (128 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (128 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_2 : valid_base 128.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 2; smt().
qed.

lemma generated_twiddle_2 :
  in_qrange (W16.of_int (1262)) /\ (coeff (W16.of_int (1262)) * Rinv) %% q = 109.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_2 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_2 ap) 128 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_2 ap) 2 1 _
    (generated_state_progress_2 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_2 ap Hinput)).
qed.

op generated_state_3 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_2 ap) 128 (W16.of_int (1262)).

lemma generated_state_progress_3 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_3 ap) 3.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hi : 0 <= 2 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 2).
  + rewrite /block /=; exact generated_valid_2.
  have Hcur : generated_block_input (generated_state_2 ap)
      (2 * block * 2) 1.
  + rewrite /block /=; exact (generated_state_input_2 ap Hinput).
  have Hr' : (coeff (W16.of_int (1262)) * Rinv) %% q = nth 0 generated_roots 2.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_2 ap) 2 1 (W16.of_int (1262))
    Hi Hv Hm (generated_state_progress_2 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_3.

qed.

lemma generated_state_call_2 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_2 ap /\ base = W64.of_int 128 /\ zeta_0 = (W16.of_int (1262)) ==>
    res = generated_state_3 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_2 ap) 128 1
    109 (W16.of_int (1262)) generated_valid_2 Hm (generated_state_input_2 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_3 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 192 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (192 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (192 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_3 : valid_base 192.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 3; smt().
qed.

lemma generated_twiddle_3 :
  in_qrange (W16.of_int (-1590)) /\ (coeff (W16.of_int (-1590)) * Rinv) %% q = 2339.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_3 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_3 ap) 192 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_3 ap) 3 1 _
    (generated_state_progress_3 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_3 ap Hinput)).
qed.

op generated_state_4 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_3 ap) 192 (W16.of_int (-1590)).

lemma generated_state_progress_4 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_4 ap) 4.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hi : 0 <= 3 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 3).
  + rewrite /block /=; exact generated_valid_3.
  have Hcur : generated_block_input (generated_state_3 ap)
      (2 * block * 3) 1.
  + rewrite /block /=; exact (generated_state_input_3 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1590)) * Rinv) %% q = nth 0 generated_roots 3.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_3 ap) 3 1 (W16.of_int (-1590))
    Hi Hv Hm (generated_state_progress_3 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_4.

qed.

lemma generated_state_call_3 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_3 ap /\ base = W64.of_int 192 /\ zeta_0 = (W16.of_int (-1590)) ==>
    res = generated_state_4 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_3 ap) 192 1
    2339 (W16.of_int (-1590)) generated_valid_3 Hm (generated_state_input_3 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_4 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 256 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (256 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (256 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_4 : valid_base 256.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 4; smt().
qed.

lemma generated_twiddle_4 :
  in_qrange (W16.of_int (1611)) /\ (coeff (W16.of_int (1611)) * Rinv) %% q = 624.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_4 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_4 ap) 256 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_4 ap) 4 1 _
    (generated_state_progress_4 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_4 ap Hinput)).
qed.

op generated_state_5 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_4 ap) 256 (W16.of_int (1611)).

lemma generated_state_progress_5 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_5 ap) 5.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hi : 0 <= 4 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 4).
  + rewrite /block /=; exact generated_valid_4.
  have Hcur : generated_block_input (generated_state_4 ap)
      (2 * block * 4) 1.
  + rewrite /block /=; exact (generated_state_input_4 ap Hinput).
  have Hr' : (coeff (W16.of_int (1611)) * Rinv) %% q = nth 0 generated_roots 4.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_4 ap) 4 1 (W16.of_int (1611))
    Hi Hv Hm (generated_state_progress_4 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_5.

qed.

lemma generated_state_call_4 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_4 ap /\ base = W64.of_int 256 /\ zeta_0 = (W16.of_int (1611)) ==>
    res = generated_state_5 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_4 ap) 256 1
    624 (W16.of_int (1611)) generated_valid_4 Hm (generated_state_input_4 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_5 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 320 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (320 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (320 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_5 : valid_base 320.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 5; smt().
qed.

lemma generated_twiddle_5 :
  in_qrange (W16.of_int (222)) /\ (coeff (W16.of_int (222)) * Rinv) %% q = 704.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_5 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_5 ap) 320 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_5 ap) 5 1 _
    (generated_state_progress_5 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_5 ap Hinput)).
qed.

op generated_state_6 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_5 ap) 320 (W16.of_int (222)).

lemma generated_state_progress_6 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_6 ap) 6.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hi : 0 <= 5 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 5).
  + rewrite /block /=; exact generated_valid_5.
  have Hcur : generated_block_input (generated_state_5 ap)
      (2 * block * 5) 1.
  + rewrite /block /=; exact (generated_state_input_5 ap Hinput).
  have Hr' : (coeff (W16.of_int (222)) * Rinv) %% q = nth 0 generated_roots 5.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_5 ap) 5 1 (W16.of_int (222))
    Hi Hv Hm (generated_state_progress_5 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_6.

qed.

lemma generated_state_call_5 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_5 ap /\ base = W64.of_int 320 /\ zeta_0 = (W16.of_int (222)) ==>
    res = generated_state_6 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_5 ap) 320 1
    704 (W16.of_int (222)) generated_valid_5 Hm (generated_state_input_5 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_6 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 384 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (384 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (384 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_6 : valid_base 384.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 6; smt().
qed.

lemma generated_twiddle_6 :
  in_qrange (W16.of_int (1164)) /\ (coeff (W16.of_int (1164)) * Rinv) %% q = 1262.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_6 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_6 ap) 384 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_6 ap) 6 1 _
    (generated_state_progress_6 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_6 ap Hinput)).
qed.

op generated_state_7 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_6 ap) 384 (W16.of_int (1164)).

lemma generated_state_progress_7 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_7 ap) 7.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hi : 0 <= 6 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 6).
  + rewrite /block /=; exact generated_valid_6.
  have Hcur : generated_block_input (generated_state_6 ap)
      (2 * block * 6) 1.
  + rewrite /block /=; exact (generated_state_input_6 ap Hinput).
  have Hr' : (coeff (W16.of_int (1164)) * Rinv) %% q = nth 0 generated_roots 6.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_6 ap) 6 1 (W16.of_int (1164))
    Hi Hv Hm (generated_state_progress_6 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_7.

qed.

lemma generated_state_call_6 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_6 ap /\ base = W64.of_int 384 /\ zeta_0 = (W16.of_int (1164)) ==>
    res = generated_state_7 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_6 ap) 384 1
    1262 (W16.of_int (1164)) generated_valid_6 Hm (generated_state_input_6 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_7 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 448 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (448 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (448 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_7 : valid_base 448.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 7; smt().
qed.

lemma generated_twiddle_7 :
  in_qrange (W16.of_int (-1346)) /\ (coeff (W16.of_int (-1346)) * Rinv) %% q = 1867.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_7 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_7 ap) 448 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_7 ap) 7 1 _
    (generated_state_progress_7 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_7 ap Hinput)).
qed.

op generated_state_8 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_7 ap) 448 (W16.of_int (-1346)).

lemma generated_state_progress_8 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_8 ap) 8.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hi : 0 <= 7 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 7).
  + rewrite /block /=; exact generated_valid_7.
  have Hcur : generated_block_input (generated_state_7 ap)
      (2 * block * 7) 1.
  + rewrite /block /=; exact (generated_state_input_7 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1346)) * Rinv) %% q = nth 0 generated_roots 7.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_7 ap) 7 1 (W16.of_int (-1346))
    Hi Hv Hm (generated_state_progress_7 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_8.

qed.

lemma generated_state_call_7 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_7 ap /\ base = W64.of_int 448 /\ zeta_0 = (W16.of_int (-1346)) ==>
    res = generated_state_8 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_7 ap) 448 1
    1867 (W16.of_int (-1346)) generated_valid_7 Hm (generated_state_input_7 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_8 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 512 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (512 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (512 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_8 : valid_base 512.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 8; smt().
qed.

lemma generated_twiddle_8 :
  in_qrange (W16.of_int (1716)) /\ (coeff (W16.of_int (1716)) * Rinv) %% q = 1611.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_8 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_8 ap) 512 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_8 ap) 8 1 _
    (generated_state_progress_8 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_8 ap Hinput)).
qed.

op generated_state_9 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_8 ap) 512 (W16.of_int (1716)).

lemma generated_state_progress_9 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_9 ap) 9.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hi : 0 <= 8 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 8).
  + rewrite /block /=; exact generated_valid_8.
  have Hcur : generated_block_input (generated_state_8 ap)
      (2 * block * 8) 1.
  + rewrite /block /=; exact (generated_state_input_8 ap Hinput).
  have Hr' : (coeff (W16.of_int (1716)) * Rinv) %% q = nth 0 generated_roots 8.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_8 ap) 8 1 (W16.of_int (1716))
    Hi Hv Hm (generated_state_progress_8 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_9.

qed.

lemma generated_state_call_8 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_8 ap /\ base = W64.of_int 512 /\ zeta_0 = (W16.of_int (1716)) ==>
    res = generated_state_9 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_8 ap) 512 1
    1611 (W16.of_int (1716)) generated_valid_8 Hm (generated_state_input_8 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_9 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 576 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (576 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (576 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_9 : valid_base 576.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 9; smt().
qed.

lemma generated_twiddle_9 :
  in_qrange (W16.of_int (-1521)) /\ (coeff (W16.of_int (-1521)) * Rinv) %% q = 222.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_9 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_9 ap) 576 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_9 ap) 9 1 _
    (generated_state_progress_9 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_9 ap Hinput)).
qed.

op generated_state_10 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_9 ap) 576 (W16.of_int (-1521)).

lemma generated_state_progress_10 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_10 ap) 10.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hi : 0 <= 9 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 9).
  + rewrite /block /=; exact generated_valid_9.
  have Hcur : generated_block_input (generated_state_9 ap)
      (2 * block * 9) 1.
  + rewrite /block /=; exact (generated_state_input_9 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1521)) * Rinv) %% q = nth 0 generated_roots 9.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_9 ap) 9 1 (W16.of_int (-1521))
    Hi Hv Hm (generated_state_progress_9 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_10.

qed.

lemma generated_state_call_9 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_9 ap /\ base = W64.of_int 576 /\ zeta_0 = (W16.of_int (-1521)) ==>
    res = generated_state_10 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_9 ap) 576 1
    222 (W16.of_int (-1521)) generated_valid_9 Hm (generated_state_input_9 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_10 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 640 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (640 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (640 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_10 : valid_base 640.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 10; smt().
qed.

lemma generated_twiddle_10 :
  in_qrange (W16.of_int (-357)) /\ (coeff (W16.of_int (-357)) * Rinv) %% q = 1484.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_10 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_10 ap) 640 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_10 ap) 10 1 _
    (generated_state_progress_10 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_10 ap Hinput)).
qed.

op generated_state_11 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_10 ap) 640 (W16.of_int (-357)).

lemma generated_state_progress_11 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_11 ap) 11.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hi : 0 <= 10 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 10).
  + rewrite /block /=; exact generated_valid_10.
  have Hcur : generated_block_input (generated_state_10 ap)
      (2 * block * 10) 1.
  + rewrite /block /=; exact (generated_state_input_10 ap Hinput).
  have Hr' : (coeff (W16.of_int (-357)) * Rinv) %% q = nth 0 generated_roots 10.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_10 ap) 10 1 (W16.of_int (-357))
    Hi Hv Hm (generated_state_progress_10 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_11.

qed.

lemma generated_state_call_10 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_10 ap /\ base = W64.of_int 640 /\ zeta_0 = (W16.of_int (-357)) ==>
    res = generated_state_11 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_10 ap) 640 1
    1484 (W16.of_int (-357)) generated_valid_10 Hm (generated_state_input_10 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_11 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input ap 704 1.
proof.
  rewrite /radix2_64_output_shape /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (704 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (704 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /second_base /q /=; smt().
qed.

lemma generated_valid_11 : valid_base 704.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 11; smt().
qed.

lemma generated_twiddle_11 :
  in_qrange (W16.of_int (395)) /\ (coeff (W16.of_int (395)) * Rinv) %% q = 256.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_11 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_block_input (generated_state_11 ap) 704 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_11 ap) 11 1 _
    (generated_state_progress_11 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_11 ap Hinput)).
qed.

op generated_state_12 (ap : W16.t Array768.t) =
  radix2_32_block_spec (generated_state_11 ap) 704 (W16.of_int (395)).

lemma generated_state_progress_12 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap => generated_progress ap (generated_state_12 ap) 12.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hi : 0 <= 11 < 12 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 11).
  + rewrite /block /=; exact generated_valid_11.
  have Hcur : generated_block_input (generated_state_11 ap)
      (2 * block * 11) 1.
  + rewrite /block /=; exact (generated_state_input_11 ap Hinput).
  have Hr' : (coeff (W16.of_int (395)) * Rinv) %% q = nth 0 generated_roots 11.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_11 ap) 11 1 (W16.of_int (395))
    Hi Hv Hm (generated_state_progress_11 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_12.

qed.

lemma generated_state_call_11 (ap : W16.t Array768.t) :
  radix2_64_output_shape ap =>
  hoare [NTRUPlus768NTTRadix2_32.M.__radix2_32_block :
    rp = generated_state_11 ap /\ base = W64.of_int 704 /\ zeta_0 = (W16.of_int (395)) ==>
    res = generated_state_12 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_11 ap) 704 1
    256 (W16.of_int (395)) generated_valid_11 Hm (generated_state_input_11 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_stage_functional (rp0 : W16.t Array768.t) :
  radix2_64_output_shape rp0 =>
  hoare [NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 : rp = rp0 ==> generated_stage rp0 res].
proof.
  move=> Hinput.
  have Hrun : hoare [NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 : rp = rp0 ==> res = generated_state_12 rp0].
  + proc.
    seq 1 : (rp = rp0); first by auto.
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
  exact (generated_state_progress_12 rp0 Hinput).
qed.

lemma generated_stage_lossless : islossless NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32.
proof.
  proc.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  call radix2_32_block_lossless.
  auto.
qed.

lemma generated_stage_total (rp0 : W16.t Array768.t) :
  radix2_64_output_shape rp0 =>
  phoare [NTRUPlus768NTTRadix2_32.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 : rp = rp0 ==> generated_stage rp0 res] = 1%r.
proof.
  move=> Hinput.
  by conseq generated_stage_lossless (generated_stage_functional rp0 Hinput).
qed.
