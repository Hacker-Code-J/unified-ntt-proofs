(* Generated from one radix-2 block/composition template. Existing word-prefix
   and machine-arithmetic helpers are reused. Whole-stage correctness is
   composed below from the generated block contract; no whole-NTT claim. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 GenericSplit.
require import NTRUPlus768BasemulAlgebra NTRUPlus768NTTSchedule.
require import NTRUPlus768NTTRadix2_8Proof.
require import NTRUMixedRadix2Adapter Radix2BufferContract.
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


op generated_roots : int list = [484; 3028; 864; 177; 874; 11; 2903; 1591; 470; 2569; 1039; 729; 963; 2682; 62; 1045; 3342; 1909; 3166; 2065; 978; 2433; 1603; 2429; 3077; 2851; 1293; 661; 1428; 1877; 2892; 2465; 2888; 1840; 1927; 1199; 901; 1637; 837; 2008; 176; 3301; 1257; 1950; 2832; 4; 2627; 3407].
op generated_exponents : int list = [2; 146; 74; 218; 38; 182; 110; 254; 14; 158; 86; 230; 50; 194; 122; 266; 26; 170; 98; 242; 62; 206; 134; 278; 10; 154; 82; 226; 46; 190; 118; 262; 22; 166; 94; 238; 58; 202; 130; 274; 34; 178; 106; 250; 70; 214; 142; 286].
op generated_twiddles : int list = [1449; 837; 901; 1637; -569; -1617; -1530; 1199; 50; -830; -625; 4; 176; -156; 1257; -1507; -380; -606; 1293; 661; 1428; -1580; -565; -992; 548; -800; 64; -371; 961; 641; 87; 630; 675; -834; 205; 54; -1081; 1351; 1413; -1331; -1673; -1267; -1558; 281; -1464; -588; 1015; 436].
op generated_input_factors : int list = [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1].

lemma generated_schedule_certificate :
  generated_exponents = map zetas192_exp [48; 49; 50; 51; 52; 53; 54; 55; 56; 57; 58; 59; 60; 61; 62; 63; 64; 65; 66; 67; 68; 69; 70; 71; 72; 73; 74; 75; 76; 77; 78; 79; 80; 81; 82; 83; 84; 85; 86; 87; 88; 89; 90; 91; 92; 93; 94; 95] /\
  generated_twiddles = map zetas192_coeff [48; 49; 50; 51; 52; 53; 54; 55; 56; 57; 58; 59; 60; 61; 62; 63; 64; 65; 66; 67; 68; 69; 70; 71; 72; 73; 74; 75; 76; 77; 78; 79; 80; 81; 82; 83; 84; 85; 86; 87; 88; 89; 90; 91; 92; 93; 94; 95].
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
  generated_prefix ap (radix2_8_prefix_spec ap base upto z) base upto root.
proof.
  move=> Hvalid Hupto Hm Hinput Hz Hroot k Hk.
  have [Hbase Hend] := valid_base_bounds base Hvalid.
  have Hkblock : 0 <= k < block by smt().
  have [Hlo Hhi] := Hinput k Hkblock.
  have Hpair := step8_pair_algebra m z ap.[base+k]
    ap.[base+block+k] root Hm Hlo Hhi Hz Hroot.
  have E0 : (radix2_8_prefix_spec ap base upto z).[base+k] =
    (radix2_8_pair z ap.[base+k] ap.[base+block+k]).`1.
  + rewrite /radix2_8_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_8_pair_at; smt().
  have E1 : (radix2_8_prefix_spec ap base upto z).[base+block+k] =
    (radix2_8_pair z ap.[base+k] ap.[base+block+k]).`2.
  + rewrite /radix2_8_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_8_pair_at; smt().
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
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_8_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root].
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  have [Hbase Hbound] := valid_base_bounds base0 Hvalid.
  proc.
  seq 3 :
    (rp = radix2_8_prefix_spec rp0 base0 0 z0 /\
     i = W64.of_int base0 /\
     stop = W64.of_int base0 + W64.of_int block /\
     zeta_0 = z0).
  + auto => />.
    rewrite radix2_8_prefix_zero 1:/# /block.
    smt().
  while (base0 <= W64.to_uint i <= base0 + block /\
         stop = W64.of_int base0 + W64.of_int block /\
         zeta_0 = z0 /\
         rp = radix2_8_prefix_spec rp0 base0 (W64.to_uint i - base0) z0 /\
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
    rewrite /radix2_8_block_spec.
    smt().
  inline NTRUPlus768NTTRadix2_8.M.__mul_i16
         NTRUPlus768NTTRadix2_8.M.__montgomery_reduce
         NTRUPlus768NTTRadix2_8.M.__barrett_reduce.
  auto => /> &hr Hi Hrp Hsem Hloop.
  rewrite W64.ultE /= in Hloop.
  rewrite (valid_base_stop_to_uint base0 Hvalid) in Hloop.
  have Hidx : 0 <= W64.to_uint i{hr} - base0 < block by smt().
  have Hcurri : W64.to_uint i{hr} = base0 + (W64.to_uint i{hr} - base0)
    by smt().
  have Hget0 :
      (radix2_8_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr}] = rp0.[W64.to_uint i{hr}].
  + have Hcurr :
        (radix2_8_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + (W64.to_uint i{hr} - base0)].
    + apply radix2_8_prefix_curr0; smt().
    move: Hcurr.
    by rewrite -Hcurri.
  have Hget1 :
      (radix2_8_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr} + block] =
      rp0.[W64.to_uint i{hr} + block].
  + have Hcurr :
        (radix2_8_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + block + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + block + (W64.to_uint i{hr} - base0)].
    + apply radix2_8_prefix_curr1; smt().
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
      (radix2_8_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[base0 + (W64.to_uint i{hr} - base0) <-
          (radix2_8_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`1]
        .[base0 + block + (W64.to_uint i{hr} - base0) <-
          (radix2_8_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`2] =
      radix2_8_prefix_spec rp0 base0
        ((W64.to_uint i{hr} - base0) + 1) z0.
  + apply radix2_8_prefix_step; smt().
  split.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  rewrite Hnext.
  have Hfinal : forall (a : W16.t Array768.t),
    a = radix2_8_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 =>
    a = radix2_8_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 /\
    generated_prefix rp0 a base0 ((W64.to_uint i{hr} - base0) + 1) root.
  + move=> a ->; split; first done.
    apply (generated_prefix_sound rp0 base0 ((W64.to_uint i{hr} - base0) + 1)
      m root z0 Hvalid _ Hm Hinput Hz Hroot); smt().
  apply Hfinal.
  rewrite -Hstep.
  rewrite /radix2_8_pair_at /radix2_8_pair /radix2_8_mul /block.
  rewrite Hget0 Haddr Hget1.
  rewrite -Hcurri Hspec_addr.
  rewrite !radix2_8_truncate_sigext_sub !radix2_8_truncate_sigext_add.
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
  phoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_8_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root] = 1%r.
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  by conseq radix2_8_block_lossless
    (generated_block_functional rp0 base0 m root z0 Hvalid Hm Hinput Hz Hroot).
qed.

(* A processed prefix of blocks and the untouched suffix of the input. *)
op generated_progress (ap rp : W16.t Array768.t) (upto : int) : bool =
  (forall b, 0 <= b < upto =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b)) /\
  (forall j, 2 * block * upto <= j < 768 => rp.[j] = ap.[j]).

op generated_stage (ap rp : W16.t Array768.t) : bool =
  forall b, 0 <= b < 48 =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b).

lemma generated_progress_zero (ap : W16.t Array768.t) :
  generated_progress ap ap 0.
proof. rewrite /generated_progress; smt(). qed.

lemma generated_future_input
    (ap rp : W16.t Array768.t) (i m : int) :
  0 <= i < 48 =>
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
  0 <= i < 48 => valid_base (2 * block * i) => 0 < m <= 5 =>
  generated_progress ap rp i =>
  generated_block_input rp (2 * block * i) m => in_qrange z =>
  (coeff z * Rinv) %% q = nth 0 generated_roots i =>
  generated_progress ap
    (radix2_8_block_spec rp (2 * block * i) z) (i + 1).
proof.
  move=> Hi Hvalid Hm [Hdone Hsuffix] Hinput Hz Hroot.
  have B : block = 8 by rewrite /block.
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
      move: Hpair; rewrite /generated_pair /radix2_8_block_spec E0 E1.
      done.
    have Hold : 0 <= b < i by smt().
    have E0 : (radix2_8_block_spec rp (2 * block * i) z)
      .[2 * block * b + k] = rp.[2 * block * b + k].
    - apply step8_block_spec_far;
        smt().
    have E1 : (radix2_8_block_spec rp (2 * block * i) z)
      .[2 * block * b + block + k] = rp.[2 * block * b + block + k].
    - apply step8_block_spec_far;
        smt().
    rewrite /generated_pair E0 E1.
    exact (Hdone b Hold k Hk).
  move=> j Hj.
  have E : (radix2_8_block_spec rp (2 * block * i) z).[j] = rp.[j].
  + apply step8_block_spec_far;
      smt().
  rewrite E; apply Hsuffix; smt().
qed.

lemma generated_progress_complete (ap rp : W16.t Array768.t) :
  generated_progress ap rp 48 => generated_stage ap rp.
proof. by move=> [Hdone _]. qed.

op generated_state_0 (ap : W16.t Array768.t) = ap.

lemma generated_state_progress_0 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_0 ap) 0.
proof. move=> _; exact (generated_progress_zero ap). qed.

lemma generated_input_block_0 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 0 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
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
  in_qrange (W16.of_int (1449)) /\ (coeff (W16.of_int (1449)) * Rinv) %% q = 484.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_0 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_0 ap) 0 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_0 ap) 0 1 _
    (generated_state_progress_0 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_0 ap Hinput)).
qed.

op generated_state_1 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_0 ap) 0 (W16.of_int (1449)).

lemma generated_state_progress_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_1 ap) 1.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hi : 0 <= 0 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 0).
  + rewrite /block /=; exact generated_valid_0.
  have Hcur : generated_block_input (generated_state_0 ap)
      (2 * block * 0) 1.
  + rewrite /block /=; exact (generated_state_input_0 ap Hinput).
  have Hr' : (coeff (W16.of_int (1449)) * Rinv) %% q = nth 0 generated_roots 0.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_0 ap) 0 1 (W16.of_int (1449))
    Hi Hv Hm (generated_state_progress_0 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_1.

qed.

lemma generated_state_call_0 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_0 ap /\ base = W64.of_int 0 /\ zeta_0 = (W16.of_int (1449)) ==>
    res = generated_state_1 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_0 ap) 0 1
    484 (W16.of_int (1449)) generated_valid_0 Hm (generated_state_input_0 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 16 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (16 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (16 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_1 : valid_base 16.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 1; smt().
qed.

lemma generated_twiddle_1 :
  in_qrange (W16.of_int (837)) /\ (coeff (W16.of_int (837)) * Rinv) %% q = 3028.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_1 ap) 16 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_1 ap) 1 1 _
    (generated_state_progress_1 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_1 ap Hinput)).
qed.

op generated_state_2 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_1 ap) 16 (W16.of_int (837)).

lemma generated_state_progress_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_2 ap) 2.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hi : 0 <= 1 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 1).
  + rewrite /block /=; exact generated_valid_1.
  have Hcur : generated_block_input (generated_state_1 ap)
      (2 * block * 1) 1.
  + rewrite /block /=; exact (generated_state_input_1 ap Hinput).
  have Hr' : (coeff (W16.of_int (837)) * Rinv) %% q = nth 0 generated_roots 1.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_1 ap) 1 1 (W16.of_int (837))
    Hi Hv Hm (generated_state_progress_1 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_2.

qed.

lemma generated_state_call_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_1 ap /\ base = W64.of_int 16 /\ zeta_0 = (W16.of_int (837)) ==>
    res = generated_state_2 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_1 ap) 16 1
    3028 (W16.of_int (837)) generated_valid_1 Hm (generated_state_input_1 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 32 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (32 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (32 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_2 : valid_base 32.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 2; smt().
qed.

lemma generated_twiddle_2 :
  in_qrange (W16.of_int (901)) /\ (coeff (W16.of_int (901)) * Rinv) %% q = 864.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_2 ap) 32 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_2 ap) 2 1 _
    (generated_state_progress_2 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_2 ap Hinput)).
qed.

op generated_state_3 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_2 ap) 32 (W16.of_int (901)).

lemma generated_state_progress_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_3 ap) 3.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hi : 0 <= 2 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 2).
  + rewrite /block /=; exact generated_valid_2.
  have Hcur : generated_block_input (generated_state_2 ap)
      (2 * block * 2) 1.
  + rewrite /block /=; exact (generated_state_input_2 ap Hinput).
  have Hr' : (coeff (W16.of_int (901)) * Rinv) %% q = nth 0 generated_roots 2.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_2 ap) 2 1 (W16.of_int (901))
    Hi Hv Hm (generated_state_progress_2 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_3.

qed.

lemma generated_state_call_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_2 ap /\ base = W64.of_int 32 /\ zeta_0 = (W16.of_int (901)) ==>
    res = generated_state_3 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_2 ap) 32 1
    864 (W16.of_int (901)) generated_valid_2 Hm (generated_state_input_2 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 48 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (48 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (48 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_3 : valid_base 48.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 3; smt().
qed.

lemma generated_twiddle_3 :
  in_qrange (W16.of_int (1637)) /\ (coeff (W16.of_int (1637)) * Rinv) %% q = 177.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_3 ap) 48 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_3 ap) 3 1 _
    (generated_state_progress_3 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_3 ap Hinput)).
qed.

op generated_state_4 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_3 ap) 48 (W16.of_int (1637)).

lemma generated_state_progress_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_4 ap) 4.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hi : 0 <= 3 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 3).
  + rewrite /block /=; exact generated_valid_3.
  have Hcur : generated_block_input (generated_state_3 ap)
      (2 * block * 3) 1.
  + rewrite /block /=; exact (generated_state_input_3 ap Hinput).
  have Hr' : (coeff (W16.of_int (1637)) * Rinv) %% q = nth 0 generated_roots 3.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_3 ap) 3 1 (W16.of_int (1637))
    Hi Hv Hm (generated_state_progress_3 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_4.

qed.

lemma generated_state_call_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_3 ap /\ base = W64.of_int 48 /\ zeta_0 = (W16.of_int (1637)) ==>
    res = generated_state_4 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_3 ap) 48 1
    177 (W16.of_int (1637)) generated_valid_3 Hm (generated_state_input_3 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 64 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (64 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (64 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_4 : valid_base 64.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 4; smt().
qed.

lemma generated_twiddle_4 :
  in_qrange (W16.of_int (-569)) /\ (coeff (W16.of_int (-569)) * Rinv) %% q = 874.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_4 ap) 64 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_4 ap) 4 1 _
    (generated_state_progress_4 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_4 ap Hinput)).
qed.

op generated_state_5 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_4 ap) 64 (W16.of_int (-569)).

lemma generated_state_progress_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_5 ap) 5.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hi : 0 <= 4 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 4).
  + rewrite /block /=; exact generated_valid_4.
  have Hcur : generated_block_input (generated_state_4 ap)
      (2 * block * 4) 1.
  + rewrite /block /=; exact (generated_state_input_4 ap Hinput).
  have Hr' : (coeff (W16.of_int (-569)) * Rinv) %% q = nth 0 generated_roots 4.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_4 ap) 4 1 (W16.of_int (-569))
    Hi Hv Hm (generated_state_progress_4 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_5.

qed.

lemma generated_state_call_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_4 ap /\ base = W64.of_int 64 /\ zeta_0 = (W16.of_int (-569)) ==>
    res = generated_state_5 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_4 ap) 64 1
    874 (W16.of_int (-569)) generated_valid_4 Hm (generated_state_input_4 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 80 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (80 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (80 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_5 : valid_base 80.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 5; smt().
qed.

lemma generated_twiddle_5 :
  in_qrange (W16.of_int (-1617)) /\ (coeff (W16.of_int (-1617)) * Rinv) %% q = 11.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_5 ap) 80 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_5 ap) 5 1 _
    (generated_state_progress_5 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_5 ap Hinput)).
qed.

op generated_state_6 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_5 ap) 80 (W16.of_int (-1617)).

lemma generated_state_progress_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_6 ap) 6.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hi : 0 <= 5 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 5).
  + rewrite /block /=; exact generated_valid_5.
  have Hcur : generated_block_input (generated_state_5 ap)
      (2 * block * 5) 1.
  + rewrite /block /=; exact (generated_state_input_5 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1617)) * Rinv) %% q = nth 0 generated_roots 5.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_5 ap) 5 1 (W16.of_int (-1617))
    Hi Hv Hm (generated_state_progress_5 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_6.

qed.

lemma generated_state_call_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_5 ap /\ base = W64.of_int 80 /\ zeta_0 = (W16.of_int (-1617)) ==>
    res = generated_state_6 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_5 ap) 80 1
    11 (W16.of_int (-1617)) generated_valid_5 Hm (generated_state_input_5 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 96 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (96 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (96 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_6 : valid_base 96.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 6; smt().
qed.

lemma generated_twiddle_6 :
  in_qrange (W16.of_int (-1530)) /\ (coeff (W16.of_int (-1530)) * Rinv) %% q = 2903.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_6 ap) 96 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_6 ap) 6 1 _
    (generated_state_progress_6 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_6 ap Hinput)).
qed.

op generated_state_7 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_6 ap) 96 (W16.of_int (-1530)).

lemma generated_state_progress_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_7 ap) 7.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hi : 0 <= 6 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 6).
  + rewrite /block /=; exact generated_valid_6.
  have Hcur : generated_block_input (generated_state_6 ap)
      (2 * block * 6) 1.
  + rewrite /block /=; exact (generated_state_input_6 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1530)) * Rinv) %% q = nth 0 generated_roots 6.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_6 ap) 6 1 (W16.of_int (-1530))
    Hi Hv Hm (generated_state_progress_6 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_7.

qed.

lemma generated_state_call_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_6 ap /\ base = W64.of_int 96 /\ zeta_0 = (W16.of_int (-1530)) ==>
    res = generated_state_7 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_6 ap) 96 1
    2903 (W16.of_int (-1530)) generated_valid_6 Hm (generated_state_input_6 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 112 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (112 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (112 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_7 : valid_base 112.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 7; smt().
qed.

lemma generated_twiddle_7 :
  in_qrange (W16.of_int (1199)) /\ (coeff (W16.of_int (1199)) * Rinv) %% q = 1591.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_7 ap) 112 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_7 ap) 7 1 _
    (generated_state_progress_7 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_7 ap Hinput)).
qed.

op generated_state_8 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_7 ap) 112 (W16.of_int (1199)).

lemma generated_state_progress_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_8 ap) 8.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hi : 0 <= 7 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 7).
  + rewrite /block /=; exact generated_valid_7.
  have Hcur : generated_block_input (generated_state_7 ap)
      (2 * block * 7) 1.
  + rewrite /block /=; exact (generated_state_input_7 ap Hinput).
  have Hr' : (coeff (W16.of_int (1199)) * Rinv) %% q = nth 0 generated_roots 7.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_7 ap) 7 1 (W16.of_int (1199))
    Hi Hv Hm (generated_state_progress_7 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_8.

qed.

lemma generated_state_call_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_7 ap /\ base = W64.of_int 112 /\ zeta_0 = (W16.of_int (1199)) ==>
    res = generated_state_8 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_7 ap) 112 1
    1591 (W16.of_int (1199)) generated_valid_7 Hm (generated_state_input_7 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 128 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (128 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (128 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_8 : valid_base 128.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 8; smt().
qed.

lemma generated_twiddle_8 :
  in_qrange (W16.of_int (50)) /\ (coeff (W16.of_int (50)) * Rinv) %% q = 470.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_8 ap) 128 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_8 ap) 8 1 _
    (generated_state_progress_8 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_8 ap Hinput)).
qed.

op generated_state_9 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_8 ap) 128 (W16.of_int (50)).

lemma generated_state_progress_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_9 ap) 9.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hi : 0 <= 8 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 8).
  + rewrite /block /=; exact generated_valid_8.
  have Hcur : generated_block_input (generated_state_8 ap)
      (2 * block * 8) 1.
  + rewrite /block /=; exact (generated_state_input_8 ap Hinput).
  have Hr' : (coeff (W16.of_int (50)) * Rinv) %% q = nth 0 generated_roots 8.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_8 ap) 8 1 (W16.of_int (50))
    Hi Hv Hm (generated_state_progress_8 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_9.

qed.

lemma generated_state_call_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_8 ap /\ base = W64.of_int 128 /\ zeta_0 = (W16.of_int (50)) ==>
    res = generated_state_9 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_8 ap) 128 1
    470 (W16.of_int (50)) generated_valid_8 Hm (generated_state_input_8 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 144 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (144 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (144 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_9 : valid_base 144.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 9; smt().
qed.

lemma generated_twiddle_9 :
  in_qrange (W16.of_int (-830)) /\ (coeff (W16.of_int (-830)) * Rinv) %% q = 2569.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_9 ap) 144 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_9 ap) 9 1 _
    (generated_state_progress_9 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_9 ap Hinput)).
qed.

op generated_state_10 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_9 ap) 144 (W16.of_int (-830)).

lemma generated_state_progress_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_10 ap) 10.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hi : 0 <= 9 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 9).
  + rewrite /block /=; exact generated_valid_9.
  have Hcur : generated_block_input (generated_state_9 ap)
      (2 * block * 9) 1.
  + rewrite /block /=; exact (generated_state_input_9 ap Hinput).
  have Hr' : (coeff (W16.of_int (-830)) * Rinv) %% q = nth 0 generated_roots 9.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_9 ap) 9 1 (W16.of_int (-830))
    Hi Hv Hm (generated_state_progress_9 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_10.

qed.

lemma generated_state_call_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_9 ap /\ base = W64.of_int 144 /\ zeta_0 = (W16.of_int (-830)) ==>
    res = generated_state_10 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_9 ap) 144 1
    2569 (W16.of_int (-830)) generated_valid_9 Hm (generated_state_input_9 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 160 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (160 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (160 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_10 : valid_base 160.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 10; smt().
qed.

lemma generated_twiddle_10 :
  in_qrange (W16.of_int (-625)) /\ (coeff (W16.of_int (-625)) * Rinv) %% q = 1039.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_10 ap) 160 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_10 ap) 10 1 _
    (generated_state_progress_10 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_10 ap Hinput)).
qed.

op generated_state_11 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_10 ap) 160 (W16.of_int (-625)).

lemma generated_state_progress_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_11 ap) 11.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hi : 0 <= 10 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 10).
  + rewrite /block /=; exact generated_valid_10.
  have Hcur : generated_block_input (generated_state_10 ap)
      (2 * block * 10) 1.
  + rewrite /block /=; exact (generated_state_input_10 ap Hinput).
  have Hr' : (coeff (W16.of_int (-625)) * Rinv) %% q = nth 0 generated_roots 10.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_10 ap) 10 1 (W16.of_int (-625))
    Hi Hv Hm (generated_state_progress_10 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_11.

qed.

lemma generated_state_call_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_10 ap /\ base = W64.of_int 160 /\ zeta_0 = (W16.of_int (-625)) ==>
    res = generated_state_11 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_10 ap) 160 1
    1039 (W16.of_int (-625)) generated_valid_10 Hm (generated_state_input_10 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 176 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (176 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (176 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_11 : valid_base 176.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 11; smt().
qed.

lemma generated_twiddle_11 :
  in_qrange (W16.of_int (4)) /\ (coeff (W16.of_int (4)) * Rinv) %% q = 729.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_11 ap) 176 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_11 ap) 11 1 _
    (generated_state_progress_11 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_11 ap Hinput)).
qed.

op generated_state_12 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_11 ap) 176 (W16.of_int (4)).

lemma generated_state_progress_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_12 ap) 12.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hi : 0 <= 11 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 11).
  + rewrite /block /=; exact generated_valid_11.
  have Hcur : generated_block_input (generated_state_11 ap)
      (2 * block * 11) 1.
  + rewrite /block /=; exact (generated_state_input_11 ap Hinput).
  have Hr' : (coeff (W16.of_int (4)) * Rinv) %% q = nth 0 generated_roots 11.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_11 ap) 11 1 (W16.of_int (4))
    Hi Hv Hm (generated_state_progress_11 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_12.

qed.

lemma generated_state_call_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_11 ap /\ base = W64.of_int 176 /\ zeta_0 = (W16.of_int (4)) ==>
    res = generated_state_12 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_11 ap) 176 1
    729 (W16.of_int (4)) generated_valid_11 Hm (generated_state_input_11 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 192 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (192 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (192 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_12 : valid_base 192.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 12; smt().
qed.

lemma generated_twiddle_12 :
  in_qrange (W16.of_int (176)) /\ (coeff (W16.of_int (176)) * Rinv) %% q = 963.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_12 ap) 192 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_12 ap) 12 1 _
    (generated_state_progress_12 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_12 ap Hinput)).
qed.

op generated_state_13 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_12 ap) 192 (W16.of_int (176)).

lemma generated_state_progress_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_13 ap) 13.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_12.
  have Hi : 0 <= 12 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 12).
  + rewrite /block /=; exact generated_valid_12.
  have Hcur : generated_block_input (generated_state_12 ap)
      (2 * block * 12) 1.
  + rewrite /block /=; exact (generated_state_input_12 ap Hinput).
  have Hr' : (coeff (W16.of_int (176)) * Rinv) %% q = nth 0 generated_roots 12.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_12 ap) 12 1 (W16.of_int (176))
    Hi Hv Hm (generated_state_progress_12 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_13.

qed.

lemma generated_state_call_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_12 ap /\ base = W64.of_int 192 /\ zeta_0 = (W16.of_int (176)) ==>
    res = generated_state_13 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_12.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_12 ap) 192 1
    963 (W16.of_int (176)) generated_valid_12 Hm (generated_state_input_12 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 208 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (208 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (208 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_13 : valid_base 208.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 13; smt().
qed.

lemma generated_twiddle_13 :
  in_qrange (W16.of_int (-156)) /\ (coeff (W16.of_int (-156)) * Rinv) %% q = 2682.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_13 ap) 208 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_13 ap) 13 1 _
    (generated_state_progress_13 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_13 ap Hinput)).
qed.

op generated_state_14 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_13 ap) 208 (W16.of_int (-156)).

lemma generated_state_progress_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_14 ap) 14.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_13.
  have Hi : 0 <= 13 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 13).
  + rewrite /block /=; exact generated_valid_13.
  have Hcur : generated_block_input (generated_state_13 ap)
      (2 * block * 13) 1.
  + rewrite /block /=; exact (generated_state_input_13 ap Hinput).
  have Hr' : (coeff (W16.of_int (-156)) * Rinv) %% q = nth 0 generated_roots 13.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_13 ap) 13 1 (W16.of_int (-156))
    Hi Hv Hm (generated_state_progress_13 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_14.

qed.

lemma generated_state_call_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_13 ap /\ base = W64.of_int 208 /\ zeta_0 = (W16.of_int (-156)) ==>
    res = generated_state_14 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_13.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_13 ap) 208 1
    2682 (W16.of_int (-156)) generated_valid_13 Hm (generated_state_input_13 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 224 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (224 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (224 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_14 : valid_base 224.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 14; smt().
qed.

lemma generated_twiddle_14 :
  in_qrange (W16.of_int (1257)) /\ (coeff (W16.of_int (1257)) * Rinv) %% q = 62.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_14 ap) 224 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_14 ap) 14 1 _
    (generated_state_progress_14 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_14 ap Hinput)).
qed.

op generated_state_15 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_14 ap) 224 (W16.of_int (1257)).

lemma generated_state_progress_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_15 ap) 15.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_14.
  have Hi : 0 <= 14 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 14).
  + rewrite /block /=; exact generated_valid_14.
  have Hcur : generated_block_input (generated_state_14 ap)
      (2 * block * 14) 1.
  + rewrite /block /=; exact (generated_state_input_14 ap Hinput).
  have Hr' : (coeff (W16.of_int (1257)) * Rinv) %% q = nth 0 generated_roots 14.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_14 ap) 14 1 (W16.of_int (1257))
    Hi Hv Hm (generated_state_progress_14 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_15.

qed.

lemma generated_state_call_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_14 ap /\ base = W64.of_int 224 /\ zeta_0 = (W16.of_int (1257)) ==>
    res = generated_state_15 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_14.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_14 ap) 224 1
    62 (W16.of_int (1257)) generated_valid_14 Hm (generated_state_input_14 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 240 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (240 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (240 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_15 : valid_base 240.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 15; smt().
qed.

lemma generated_twiddle_15 :
  in_qrange (W16.of_int (-1507)) /\ (coeff (W16.of_int (-1507)) * Rinv) %% q = 1045.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_15 ap) 240 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_15 ap) 15 1 _
    (generated_state_progress_15 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_15 ap Hinput)).
qed.

op generated_state_16 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_15 ap) 240 (W16.of_int (-1507)).

lemma generated_state_progress_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_16 ap) 16.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_15.
  have Hi : 0 <= 15 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 15).
  + rewrite /block /=; exact generated_valid_15.
  have Hcur : generated_block_input (generated_state_15 ap)
      (2 * block * 15) 1.
  + rewrite /block /=; exact (generated_state_input_15 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1507)) * Rinv) %% q = nth 0 generated_roots 15.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_15 ap) 15 1 (W16.of_int (-1507))
    Hi Hv Hm (generated_state_progress_15 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_16.

qed.

lemma generated_state_call_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_15 ap /\ base = W64.of_int 240 /\ zeta_0 = (W16.of_int (-1507)) ==>
    res = generated_state_16 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_15.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_15 ap) 240 1
    1045 (W16.of_int (-1507)) generated_valid_15 Hm (generated_state_input_15 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 256 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (256 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (256 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_16 : valid_base 256.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 16; smt().
qed.

lemma generated_twiddle_16 :
  in_qrange (W16.of_int (-380)) /\ (coeff (W16.of_int (-380)) * Rinv) %% q = 3342.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_16 ap) 256 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_16 ap) 16 1 _
    (generated_state_progress_16 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_16 ap Hinput)).
qed.

op generated_state_17 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_16 ap) 256 (W16.of_int (-380)).

lemma generated_state_progress_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_17 ap) 17.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_16.
  have Hi : 0 <= 16 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 16).
  + rewrite /block /=; exact generated_valid_16.
  have Hcur : generated_block_input (generated_state_16 ap)
      (2 * block * 16) 1.
  + rewrite /block /=; exact (generated_state_input_16 ap Hinput).
  have Hr' : (coeff (W16.of_int (-380)) * Rinv) %% q = nth 0 generated_roots 16.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_16 ap) 16 1 (W16.of_int (-380))
    Hi Hv Hm (generated_state_progress_16 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_17.

qed.

lemma generated_state_call_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_16 ap /\ base = W64.of_int 256 /\ zeta_0 = (W16.of_int (-380)) ==>
    res = generated_state_17 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_16.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_16 ap) 256 1
    3342 (W16.of_int (-380)) generated_valid_16 Hm (generated_state_input_16 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 272 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (272 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (272 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_17 : valid_base 272.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 17; smt().
qed.

lemma generated_twiddle_17 :
  in_qrange (W16.of_int (-606)) /\ (coeff (W16.of_int (-606)) * Rinv) %% q = 1909.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_17 ap) 272 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_17 ap) 17 1 _
    (generated_state_progress_17 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_17 ap Hinput)).
qed.

op generated_state_18 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_17 ap) 272 (W16.of_int (-606)).

lemma generated_state_progress_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_18 ap) 18.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_17.
  have Hi : 0 <= 17 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 17).
  + rewrite /block /=; exact generated_valid_17.
  have Hcur : generated_block_input (generated_state_17 ap)
      (2 * block * 17) 1.
  + rewrite /block /=; exact (generated_state_input_17 ap Hinput).
  have Hr' : (coeff (W16.of_int (-606)) * Rinv) %% q = nth 0 generated_roots 17.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_17 ap) 17 1 (W16.of_int (-606))
    Hi Hv Hm (generated_state_progress_17 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_18.

qed.

lemma generated_state_call_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_17 ap /\ base = W64.of_int 272 /\ zeta_0 = (W16.of_int (-606)) ==>
    res = generated_state_18 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_17.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_17 ap) 272 1
    1909 (W16.of_int (-606)) generated_valid_17 Hm (generated_state_input_17 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 288 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (288 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (288 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_18 : valid_base 288.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 18; smt().
qed.

lemma generated_twiddle_18 :
  in_qrange (W16.of_int (1293)) /\ (coeff (W16.of_int (1293)) * Rinv) %% q = 3166.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_18 ap) 288 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_18 ap) 18 1 _
    (generated_state_progress_18 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_18 ap Hinput)).
qed.

op generated_state_19 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_18 ap) 288 (W16.of_int (1293)).

lemma generated_state_progress_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_19 ap) 19.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_18.
  have Hi : 0 <= 18 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 18).
  + rewrite /block /=; exact generated_valid_18.
  have Hcur : generated_block_input (generated_state_18 ap)
      (2 * block * 18) 1.
  + rewrite /block /=; exact (generated_state_input_18 ap Hinput).
  have Hr' : (coeff (W16.of_int (1293)) * Rinv) %% q = nth 0 generated_roots 18.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_18 ap) 18 1 (W16.of_int (1293))
    Hi Hv Hm (generated_state_progress_18 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_19.

qed.

lemma generated_state_call_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_18 ap /\ base = W64.of_int 288 /\ zeta_0 = (W16.of_int (1293)) ==>
    res = generated_state_19 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_18.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_18 ap) 288 1
    3166 (W16.of_int (1293)) generated_valid_18 Hm (generated_state_input_18 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 304 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (304 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (304 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_19 : valid_base 304.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 19; smt().
qed.

lemma generated_twiddle_19 :
  in_qrange (W16.of_int (661)) /\ (coeff (W16.of_int (661)) * Rinv) %% q = 2065.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_19 ap) 304 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_19 ap) 19 1 _
    (generated_state_progress_19 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_19 ap Hinput)).
qed.

op generated_state_20 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_19 ap) 304 (W16.of_int (661)).

lemma generated_state_progress_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_20 ap) 20.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_19.
  have Hi : 0 <= 19 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 19).
  + rewrite /block /=; exact generated_valid_19.
  have Hcur : generated_block_input (generated_state_19 ap)
      (2 * block * 19) 1.
  + rewrite /block /=; exact (generated_state_input_19 ap Hinput).
  have Hr' : (coeff (W16.of_int (661)) * Rinv) %% q = nth 0 generated_roots 19.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_19 ap) 19 1 (W16.of_int (661))
    Hi Hv Hm (generated_state_progress_19 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_20.

qed.

lemma generated_state_call_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_19 ap /\ base = W64.of_int 304 /\ zeta_0 = (W16.of_int (661)) ==>
    res = generated_state_20 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_19.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_19 ap) 304 1
    2065 (W16.of_int (661)) generated_valid_19 Hm (generated_state_input_19 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 320 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (320 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (320 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_20 : valid_base 320.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 20; smt().
qed.

lemma generated_twiddle_20 :
  in_qrange (W16.of_int (1428)) /\ (coeff (W16.of_int (1428)) * Rinv) %% q = 978.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_20 ap) 320 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_20 ap) 20 1 _
    (generated_state_progress_20 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_20 ap Hinput)).
qed.

op generated_state_21 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_20 ap) 320 (W16.of_int (1428)).

lemma generated_state_progress_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_21 ap) 21.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_20.
  have Hi : 0 <= 20 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 20).
  + rewrite /block /=; exact generated_valid_20.
  have Hcur : generated_block_input (generated_state_20 ap)
      (2 * block * 20) 1.
  + rewrite /block /=; exact (generated_state_input_20 ap Hinput).
  have Hr' : (coeff (W16.of_int (1428)) * Rinv) %% q = nth 0 generated_roots 20.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_20 ap) 20 1 (W16.of_int (1428))
    Hi Hv Hm (generated_state_progress_20 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_21.

qed.

lemma generated_state_call_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_20 ap /\ base = W64.of_int 320 /\ zeta_0 = (W16.of_int (1428)) ==>
    res = generated_state_21 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_20.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_20 ap) 320 1
    978 (W16.of_int (1428)) generated_valid_20 Hm (generated_state_input_20 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 336 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (336 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (336 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_21 : valid_base 336.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 21; smt().
qed.

lemma generated_twiddle_21 :
  in_qrange (W16.of_int (-1580)) /\ (coeff (W16.of_int (-1580)) * Rinv) %% q = 2433.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_21 ap) 336 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_21 ap) 21 1 _
    (generated_state_progress_21 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_21 ap Hinput)).
qed.

op generated_state_22 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_21 ap) 336 (W16.of_int (-1580)).

lemma generated_state_progress_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_22 ap) 22.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_21.
  have Hi : 0 <= 21 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 21).
  + rewrite /block /=; exact generated_valid_21.
  have Hcur : generated_block_input (generated_state_21 ap)
      (2 * block * 21) 1.
  + rewrite /block /=; exact (generated_state_input_21 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1580)) * Rinv) %% q = nth 0 generated_roots 21.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_21 ap) 21 1 (W16.of_int (-1580))
    Hi Hv Hm (generated_state_progress_21 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_22.

qed.

lemma generated_state_call_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_21 ap /\ base = W64.of_int 336 /\ zeta_0 = (W16.of_int (-1580)) ==>
    res = generated_state_22 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_21.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_21 ap) 336 1
    2433 (W16.of_int (-1580)) generated_valid_21 Hm (generated_state_input_21 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 352 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (352 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (352 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_22 : valid_base 352.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 22; smt().
qed.

lemma generated_twiddle_22 :
  in_qrange (W16.of_int (-565)) /\ (coeff (W16.of_int (-565)) * Rinv) %% q = 1603.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_22 ap) 352 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_22 ap) 22 1 _
    (generated_state_progress_22 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_22 ap Hinput)).
qed.

op generated_state_23 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_22 ap) 352 (W16.of_int (-565)).

lemma generated_state_progress_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_23 ap) 23.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_22.
  have Hi : 0 <= 22 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 22).
  + rewrite /block /=; exact generated_valid_22.
  have Hcur : generated_block_input (generated_state_22 ap)
      (2 * block * 22) 1.
  + rewrite /block /=; exact (generated_state_input_22 ap Hinput).
  have Hr' : (coeff (W16.of_int (-565)) * Rinv) %% q = nth 0 generated_roots 22.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_22 ap) 22 1 (W16.of_int (-565))
    Hi Hv Hm (generated_state_progress_22 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_23.

qed.

lemma generated_state_call_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_22 ap /\ base = W64.of_int 352 /\ zeta_0 = (W16.of_int (-565)) ==>
    res = generated_state_23 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_22.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_22 ap) 352 1
    1603 (W16.of_int (-565)) generated_valid_22 Hm (generated_state_input_22 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 368 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (368 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (368 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_23 : valid_base 368.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 23; smt().
qed.

lemma generated_twiddle_23 :
  in_qrange (W16.of_int (-992)) /\ (coeff (W16.of_int (-992)) * Rinv) %% q = 2429.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_23 ap) 368 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_23 ap) 23 1 _
    (generated_state_progress_23 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_23 ap Hinput)).
qed.

op generated_state_24 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_23 ap) 368 (W16.of_int (-992)).

lemma generated_state_progress_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_24 ap) 24.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_23.
  have Hi : 0 <= 23 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 23).
  + rewrite /block /=; exact generated_valid_23.
  have Hcur : generated_block_input (generated_state_23 ap)
      (2 * block * 23) 1.
  + rewrite /block /=; exact (generated_state_input_23 ap Hinput).
  have Hr' : (coeff (W16.of_int (-992)) * Rinv) %% q = nth 0 generated_roots 23.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_23 ap) 23 1 (W16.of_int (-992))
    Hi Hv Hm (generated_state_progress_23 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_24.

qed.

lemma generated_state_call_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_23 ap /\ base = W64.of_int 368 /\ zeta_0 = (W16.of_int (-992)) ==>
    res = generated_state_24 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_23.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_23 ap) 368 1
    2429 (W16.of_int (-992)) generated_valid_23 Hm (generated_state_input_23 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 384 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (384 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (384 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_24 : valid_base 384.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 24; smt().
qed.

lemma generated_twiddle_24 :
  in_qrange (W16.of_int (548)) /\ (coeff (W16.of_int (548)) * Rinv) %% q = 3077.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_24 ap) 384 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_24 ap) 24 1 _
    (generated_state_progress_24 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_24 ap Hinput)).
qed.

op generated_state_25 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_24 ap) 384 (W16.of_int (548)).

lemma generated_state_progress_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_25 ap) 25.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_24.
  have Hi : 0 <= 24 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 24).
  + rewrite /block /=; exact generated_valid_24.
  have Hcur : generated_block_input (generated_state_24 ap)
      (2 * block * 24) 1.
  + rewrite /block /=; exact (generated_state_input_24 ap Hinput).
  have Hr' : (coeff (W16.of_int (548)) * Rinv) %% q = nth 0 generated_roots 24.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_24 ap) 24 1 (W16.of_int (548))
    Hi Hv Hm (generated_state_progress_24 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_25.

qed.

lemma generated_state_call_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_24 ap /\ base = W64.of_int 384 /\ zeta_0 = (W16.of_int (548)) ==>
    res = generated_state_25 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_24.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_24 ap) 384 1
    3077 (W16.of_int (548)) generated_valid_24 Hm (generated_state_input_24 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 400 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (400 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (400 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_25 : valid_base 400.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 25; smt().
qed.

lemma generated_twiddle_25 :
  in_qrange (W16.of_int (-800)) /\ (coeff (W16.of_int (-800)) * Rinv) %% q = 2851.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_25 ap) 400 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_25 ap) 25 1 _
    (generated_state_progress_25 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_25 ap Hinput)).
qed.

op generated_state_26 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_25 ap) 400 (W16.of_int (-800)).

lemma generated_state_progress_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_26 ap) 26.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_25.
  have Hi : 0 <= 25 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 25).
  + rewrite /block /=; exact generated_valid_25.
  have Hcur : generated_block_input (generated_state_25 ap)
      (2 * block * 25) 1.
  + rewrite /block /=; exact (generated_state_input_25 ap Hinput).
  have Hr' : (coeff (W16.of_int (-800)) * Rinv) %% q = nth 0 generated_roots 25.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_25 ap) 25 1 (W16.of_int (-800))
    Hi Hv Hm (generated_state_progress_25 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_26.

qed.

lemma generated_state_call_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_25 ap /\ base = W64.of_int 400 /\ zeta_0 = (W16.of_int (-800)) ==>
    res = generated_state_26 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_25.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_25 ap) 400 1
    2851 (W16.of_int (-800)) generated_valid_25 Hm (generated_state_input_25 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 416 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (416 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (416 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_26 : valid_base 416.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 26; smt().
qed.

lemma generated_twiddle_26 :
  in_qrange (W16.of_int (64)) /\ (coeff (W16.of_int (64)) * Rinv) %% q = 1293.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_26 ap) 416 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_26 ap) 26 1 _
    (generated_state_progress_26 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_26 ap Hinput)).
qed.

op generated_state_27 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_26 ap) 416 (W16.of_int (64)).

lemma generated_state_progress_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_27 ap) 27.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_26.
  have Hi : 0 <= 26 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 26).
  + rewrite /block /=; exact generated_valid_26.
  have Hcur : generated_block_input (generated_state_26 ap)
      (2 * block * 26) 1.
  + rewrite /block /=; exact (generated_state_input_26 ap Hinput).
  have Hr' : (coeff (W16.of_int (64)) * Rinv) %% q = nth 0 generated_roots 26.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_26 ap) 26 1 (W16.of_int (64))
    Hi Hv Hm (generated_state_progress_26 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_27.

qed.

lemma generated_state_call_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_26 ap /\ base = W64.of_int 416 /\ zeta_0 = (W16.of_int (64)) ==>
    res = generated_state_27 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_26.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_26 ap) 416 1
    1293 (W16.of_int (64)) generated_valid_26 Hm (generated_state_input_26 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 432 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (432 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (432 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_27 : valid_base 432.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 27; smt().
qed.

lemma generated_twiddle_27 :
  in_qrange (W16.of_int (-371)) /\ (coeff (W16.of_int (-371)) * Rinv) %% q = 661.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_27 ap) 432 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_27 ap) 27 1 _
    (generated_state_progress_27 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_27 ap Hinput)).
qed.

op generated_state_28 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_27 ap) 432 (W16.of_int (-371)).

lemma generated_state_progress_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_28 ap) 28.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_27.
  have Hi : 0 <= 27 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 27).
  + rewrite /block /=; exact generated_valid_27.
  have Hcur : generated_block_input (generated_state_27 ap)
      (2 * block * 27) 1.
  + rewrite /block /=; exact (generated_state_input_27 ap Hinput).
  have Hr' : (coeff (W16.of_int (-371)) * Rinv) %% q = nth 0 generated_roots 27.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_27 ap) 27 1 (W16.of_int (-371))
    Hi Hv Hm (generated_state_progress_27 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_28.

qed.

lemma generated_state_call_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_27 ap /\ base = W64.of_int 432 /\ zeta_0 = (W16.of_int (-371)) ==>
    res = generated_state_28 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_27.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_27 ap) 432 1
    661 (W16.of_int (-371)) generated_valid_27 Hm (generated_state_input_27 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 448 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (448 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (448 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_28 : valid_base 448.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 28; smt().
qed.

lemma generated_twiddle_28 :
  in_qrange (W16.of_int (961)) /\ (coeff (W16.of_int (961)) * Rinv) %% q = 1428.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_28 ap) 448 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_28 ap) 28 1 _
    (generated_state_progress_28 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_28 ap Hinput)).
qed.

op generated_state_29 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_28 ap) 448 (W16.of_int (961)).

lemma generated_state_progress_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_29 ap) 29.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_28.
  have Hi : 0 <= 28 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 28).
  + rewrite /block /=; exact generated_valid_28.
  have Hcur : generated_block_input (generated_state_28 ap)
      (2 * block * 28) 1.
  + rewrite /block /=; exact (generated_state_input_28 ap Hinput).
  have Hr' : (coeff (W16.of_int (961)) * Rinv) %% q = nth 0 generated_roots 28.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_28 ap) 28 1 (W16.of_int (961))
    Hi Hv Hm (generated_state_progress_28 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_29.

qed.

lemma generated_state_call_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_28 ap /\ base = W64.of_int 448 /\ zeta_0 = (W16.of_int (961)) ==>
    res = generated_state_29 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_28.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_28 ap) 448 1
    1428 (W16.of_int (961)) generated_valid_28 Hm (generated_state_input_28 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 464 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (464 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (464 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_29 : valid_base 464.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 29; smt().
qed.

lemma generated_twiddle_29 :
  in_qrange (W16.of_int (641)) /\ (coeff (W16.of_int (641)) * Rinv) %% q = 1877.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_29 ap) 464 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_29 ap) 29 1 _
    (generated_state_progress_29 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_29 ap Hinput)).
qed.

op generated_state_30 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_29 ap) 464 (W16.of_int (641)).

lemma generated_state_progress_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_30 ap) 30.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_29.
  have Hi : 0 <= 29 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 29).
  + rewrite /block /=; exact generated_valid_29.
  have Hcur : generated_block_input (generated_state_29 ap)
      (2 * block * 29) 1.
  + rewrite /block /=; exact (generated_state_input_29 ap Hinput).
  have Hr' : (coeff (W16.of_int (641)) * Rinv) %% q = nth 0 generated_roots 29.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_29 ap) 29 1 (W16.of_int (641))
    Hi Hv Hm (generated_state_progress_29 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_30.

qed.

lemma generated_state_call_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_29 ap /\ base = W64.of_int 464 /\ zeta_0 = (W16.of_int (641)) ==>
    res = generated_state_30 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_29.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_29 ap) 464 1
    1877 (W16.of_int (641)) generated_valid_29 Hm (generated_state_input_29 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 480 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (480 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (480 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_30 : valid_base 480.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 30; smt().
qed.

lemma generated_twiddle_30 :
  in_qrange (W16.of_int (87)) /\ (coeff (W16.of_int (87)) * Rinv) %% q = 2892.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_30 ap) 480 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_30 ap) 30 1 _
    (generated_state_progress_30 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_30 ap Hinput)).
qed.

op generated_state_31 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_30 ap) 480 (W16.of_int (87)).

lemma generated_state_progress_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_31 ap) 31.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_30.
  have Hi : 0 <= 30 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 30).
  + rewrite /block /=; exact generated_valid_30.
  have Hcur : generated_block_input (generated_state_30 ap)
      (2 * block * 30) 1.
  + rewrite /block /=; exact (generated_state_input_30 ap Hinput).
  have Hr' : (coeff (W16.of_int (87)) * Rinv) %% q = nth 0 generated_roots 30.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_30 ap) 30 1 (W16.of_int (87))
    Hi Hv Hm (generated_state_progress_30 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_31.

qed.

lemma generated_state_call_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_30 ap /\ base = W64.of_int 480 /\ zeta_0 = (W16.of_int (87)) ==>
    res = generated_state_31 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_30.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_30 ap) 480 1
    2892 (W16.of_int (87)) generated_valid_30 Hm (generated_state_input_30 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 496 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (496 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (496 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_31 : valid_base 496.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 31; smt().
qed.

lemma generated_twiddle_31 :
  in_qrange (W16.of_int (630)) /\ (coeff (W16.of_int (630)) * Rinv) %% q = 2465.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_31 ap) 496 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_31 ap) 31 1 _
    (generated_state_progress_31 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_31 ap Hinput)).
qed.

op generated_state_32 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_31 ap) 496 (W16.of_int (630)).

lemma generated_state_progress_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_32 ap) 32.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_31.
  have Hi : 0 <= 31 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 31).
  + rewrite /block /=; exact generated_valid_31.
  have Hcur : generated_block_input (generated_state_31 ap)
      (2 * block * 31) 1.
  + rewrite /block /=; exact (generated_state_input_31 ap Hinput).
  have Hr' : (coeff (W16.of_int (630)) * Rinv) %% q = nth 0 generated_roots 31.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_31 ap) 31 1 (W16.of_int (630))
    Hi Hv Hm (generated_state_progress_31 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_32.

qed.

lemma generated_state_call_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_31 ap /\ base = W64.of_int 496 /\ zeta_0 = (W16.of_int (630)) ==>
    res = generated_state_32 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_31.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_31 ap) 496 1
    2465 (W16.of_int (630)) generated_valid_31 Hm (generated_state_input_31 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 512 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (512 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (512 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_32 : valid_base 512.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 32; smt().
qed.

lemma generated_twiddle_32 :
  in_qrange (W16.of_int (675)) /\ (coeff (W16.of_int (675)) * Rinv) %% q = 2888.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_32 ap) 512 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_32 ap) 32 1 _
    (generated_state_progress_32 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_32 ap Hinput)).
qed.

op generated_state_33 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_32 ap) 512 (W16.of_int (675)).

lemma generated_state_progress_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_33 ap) 33.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_32.
  have Hi : 0 <= 32 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 32).
  + rewrite /block /=; exact generated_valid_32.
  have Hcur : generated_block_input (generated_state_32 ap)
      (2 * block * 32) 1.
  + rewrite /block /=; exact (generated_state_input_32 ap Hinput).
  have Hr' : (coeff (W16.of_int (675)) * Rinv) %% q = nth 0 generated_roots 32.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_32 ap) 32 1 (W16.of_int (675))
    Hi Hv Hm (generated_state_progress_32 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_33.

qed.

lemma generated_state_call_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_32 ap /\ base = W64.of_int 512 /\ zeta_0 = (W16.of_int (675)) ==>
    res = generated_state_33 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_32.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_32 ap) 512 1
    2888 (W16.of_int (675)) generated_valid_32 Hm (generated_state_input_32 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 528 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (528 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (528 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_33 : valid_base 528.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 33; smt().
qed.

lemma generated_twiddle_33 :
  in_qrange (W16.of_int (-834)) /\ (coeff (W16.of_int (-834)) * Rinv) %% q = 1840.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_33 ap) 528 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_33 ap) 33 1 _
    (generated_state_progress_33 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_33 ap Hinput)).
qed.

op generated_state_34 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_33 ap) 528 (W16.of_int (-834)).

lemma generated_state_progress_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_34 ap) 34.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_33.
  have Hi : 0 <= 33 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 33).
  + rewrite /block /=; exact generated_valid_33.
  have Hcur : generated_block_input (generated_state_33 ap)
      (2 * block * 33) 1.
  + rewrite /block /=; exact (generated_state_input_33 ap Hinput).
  have Hr' : (coeff (W16.of_int (-834)) * Rinv) %% q = nth 0 generated_roots 33.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_33 ap) 33 1 (W16.of_int (-834))
    Hi Hv Hm (generated_state_progress_33 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_34.

qed.

lemma generated_state_call_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_33 ap /\ base = W64.of_int 528 /\ zeta_0 = (W16.of_int (-834)) ==>
    res = generated_state_34 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_33.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_33 ap) 528 1
    1840 (W16.of_int (-834)) generated_valid_33 Hm (generated_state_input_33 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 544 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (544 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (544 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_34 : valid_base 544.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 34; smt().
qed.

lemma generated_twiddle_34 :
  in_qrange (W16.of_int (205)) /\ (coeff (W16.of_int (205)) * Rinv) %% q = 1927.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_34 ap) 544 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_34 ap) 34 1 _
    (generated_state_progress_34 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_34 ap Hinput)).
qed.

op generated_state_35 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_34 ap) 544 (W16.of_int (205)).

lemma generated_state_progress_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_35 ap) 35.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_34.
  have Hi : 0 <= 34 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 34).
  + rewrite /block /=; exact generated_valid_34.
  have Hcur : generated_block_input (generated_state_34 ap)
      (2 * block * 34) 1.
  + rewrite /block /=; exact (generated_state_input_34 ap Hinput).
  have Hr' : (coeff (W16.of_int (205)) * Rinv) %% q = nth 0 generated_roots 34.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_34 ap) 34 1 (W16.of_int (205))
    Hi Hv Hm (generated_state_progress_34 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_35.

qed.

lemma generated_state_call_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_34 ap /\ base = W64.of_int 544 /\ zeta_0 = (W16.of_int (205)) ==>
    res = generated_state_35 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_34.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_34 ap) 544 1
    1927 (W16.of_int (205)) generated_valid_34 Hm (generated_state_input_34 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 560 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (560 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (560 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_35 : valid_base 560.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 35; smt().
qed.

lemma generated_twiddle_35 :
  in_qrange (W16.of_int (54)) /\ (coeff (W16.of_int (54)) * Rinv) %% q = 1199.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_35 ap) 560 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_35 ap) 35 1 _
    (generated_state_progress_35 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_35 ap Hinput)).
qed.

op generated_state_36 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_35 ap) 560 (W16.of_int (54)).

lemma generated_state_progress_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_36 ap) 36.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_35.
  have Hi : 0 <= 35 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 35).
  + rewrite /block /=; exact generated_valid_35.
  have Hcur : generated_block_input (generated_state_35 ap)
      (2 * block * 35) 1.
  + rewrite /block /=; exact (generated_state_input_35 ap Hinput).
  have Hr' : (coeff (W16.of_int (54)) * Rinv) %% q = nth 0 generated_roots 35.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_35 ap) 35 1 (W16.of_int (54))
    Hi Hv Hm (generated_state_progress_35 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_36.

qed.

lemma generated_state_call_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_35 ap /\ base = W64.of_int 560 /\ zeta_0 = (W16.of_int (54)) ==>
    res = generated_state_36 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_35.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_35 ap) 560 1
    1199 (W16.of_int (54)) generated_valid_35 Hm (generated_state_input_35 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 576 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (576 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (576 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_36 : valid_base 576.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 36; smt().
qed.

lemma generated_twiddle_36 :
  in_qrange (W16.of_int (-1081)) /\ (coeff (W16.of_int (-1081)) * Rinv) %% q = 901.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_36 ap) 576 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_36 ap) 36 1 _
    (generated_state_progress_36 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_36 ap Hinput)).
qed.

op generated_state_37 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_36 ap) 576 (W16.of_int (-1081)).

lemma generated_state_progress_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_37 ap) 37.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_36.
  have Hi : 0 <= 36 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 36).
  + rewrite /block /=; exact generated_valid_36.
  have Hcur : generated_block_input (generated_state_36 ap)
      (2 * block * 36) 1.
  + rewrite /block /=; exact (generated_state_input_36 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1081)) * Rinv) %% q = nth 0 generated_roots 36.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_36 ap) 36 1 (W16.of_int (-1081))
    Hi Hv Hm (generated_state_progress_36 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_37.

qed.

lemma generated_state_call_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_36 ap /\ base = W64.of_int 576 /\ zeta_0 = (W16.of_int (-1081)) ==>
    res = generated_state_37 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_36.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_36 ap) 576 1
    901 (W16.of_int (-1081)) generated_valid_36 Hm (generated_state_input_36 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 592 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (592 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (592 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_37 : valid_base 592.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 37; smt().
qed.

lemma generated_twiddle_37 :
  in_qrange (W16.of_int (1351)) /\ (coeff (W16.of_int (1351)) * Rinv) %% q = 1637.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_37 ap) 592 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_37 ap) 37 1 _
    (generated_state_progress_37 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_37 ap Hinput)).
qed.

op generated_state_38 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_37 ap) 592 (W16.of_int (1351)).

lemma generated_state_progress_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_38 ap) 38.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_37.
  have Hi : 0 <= 37 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 37).
  + rewrite /block /=; exact generated_valid_37.
  have Hcur : generated_block_input (generated_state_37 ap)
      (2 * block * 37) 1.
  + rewrite /block /=; exact (generated_state_input_37 ap Hinput).
  have Hr' : (coeff (W16.of_int (1351)) * Rinv) %% q = nth 0 generated_roots 37.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_37 ap) 37 1 (W16.of_int (1351))
    Hi Hv Hm (generated_state_progress_37 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_38.

qed.

lemma generated_state_call_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_37 ap /\ base = W64.of_int 592 /\ zeta_0 = (W16.of_int (1351)) ==>
    res = generated_state_38 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_37.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_37 ap) 592 1
    1637 (W16.of_int (1351)) generated_valid_37 Hm (generated_state_input_37 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 608 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (608 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (608 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_38 : valid_base 608.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 38; smt().
qed.

lemma generated_twiddle_38 :
  in_qrange (W16.of_int (1413)) /\ (coeff (W16.of_int (1413)) * Rinv) %% q = 837.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_38 ap) 608 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_38 ap) 38 1 _
    (generated_state_progress_38 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_38 ap Hinput)).
qed.

op generated_state_39 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_38 ap) 608 (W16.of_int (1413)).

lemma generated_state_progress_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_39 ap) 39.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_38.
  have Hi : 0 <= 38 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 38).
  + rewrite /block /=; exact generated_valid_38.
  have Hcur : generated_block_input (generated_state_38 ap)
      (2 * block * 38) 1.
  + rewrite /block /=; exact (generated_state_input_38 ap Hinput).
  have Hr' : (coeff (W16.of_int (1413)) * Rinv) %% q = nth 0 generated_roots 38.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_38 ap) 38 1 (W16.of_int (1413))
    Hi Hv Hm (generated_state_progress_38 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_39.

qed.

lemma generated_state_call_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_38 ap /\ base = W64.of_int 608 /\ zeta_0 = (W16.of_int (1413)) ==>
    res = generated_state_39 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_38.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_38 ap) 608 1
    837 (W16.of_int (1413)) generated_valid_38 Hm (generated_state_input_38 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 624 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (624 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (624 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_39 : valid_base 624.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 39; smt().
qed.

lemma generated_twiddle_39 :
  in_qrange (W16.of_int (-1331)) /\ (coeff (W16.of_int (-1331)) * Rinv) %% q = 2008.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_39 ap) 624 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_39 ap) 39 1 _
    (generated_state_progress_39 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_39 ap Hinput)).
qed.

op generated_state_40 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_39 ap) 624 (W16.of_int (-1331)).

lemma generated_state_progress_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_40 ap) 40.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_39.
  have Hi : 0 <= 39 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 39).
  + rewrite /block /=; exact generated_valid_39.
  have Hcur : generated_block_input (generated_state_39 ap)
      (2 * block * 39) 1.
  + rewrite /block /=; exact (generated_state_input_39 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1331)) * Rinv) %% q = nth 0 generated_roots 39.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_39 ap) 39 1 (W16.of_int (-1331))
    Hi Hv Hm (generated_state_progress_39 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_40.

qed.

lemma generated_state_call_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_39 ap /\ base = W64.of_int 624 /\ zeta_0 = (W16.of_int (-1331)) ==>
    res = generated_state_40 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_39.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_39 ap) 624 1
    2008 (W16.of_int (-1331)) generated_valid_39 Hm (generated_state_input_39 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 640 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (640 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (640 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_40 : valid_base 640.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 40; smt().
qed.

lemma generated_twiddle_40 :
  in_qrange (W16.of_int (-1673)) /\ (coeff (W16.of_int (-1673)) * Rinv) %% q = 176.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_40 ap) 640 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_40 ap) 40 1 _
    (generated_state_progress_40 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_40 ap Hinput)).
qed.

op generated_state_41 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_40 ap) 640 (W16.of_int (-1673)).

lemma generated_state_progress_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_41 ap) 41.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_40.
  have Hi : 0 <= 40 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 40).
  + rewrite /block /=; exact generated_valid_40.
  have Hcur : generated_block_input (generated_state_40 ap)
      (2 * block * 40) 1.
  + rewrite /block /=; exact (generated_state_input_40 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1673)) * Rinv) %% q = nth 0 generated_roots 40.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_40 ap) 40 1 (W16.of_int (-1673))
    Hi Hv Hm (generated_state_progress_40 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_41.

qed.

lemma generated_state_call_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_40 ap /\ base = W64.of_int 640 /\ zeta_0 = (W16.of_int (-1673)) ==>
    res = generated_state_41 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_40.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_40 ap) 640 1
    176 (W16.of_int (-1673)) generated_valid_40 Hm (generated_state_input_40 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 656 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (656 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (656 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_41 : valid_base 656.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 41; smt().
qed.

lemma generated_twiddle_41 :
  in_qrange (W16.of_int (-1267)) /\ (coeff (W16.of_int (-1267)) * Rinv) %% q = 3301.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_41 ap) 656 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_41 ap) 41 1 _
    (generated_state_progress_41 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_41 ap Hinput)).
qed.

op generated_state_42 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_41 ap) 656 (W16.of_int (-1267)).

lemma generated_state_progress_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_42 ap) 42.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_41.
  have Hi : 0 <= 41 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 41).
  + rewrite /block /=; exact generated_valid_41.
  have Hcur : generated_block_input (generated_state_41 ap)
      (2 * block * 41) 1.
  + rewrite /block /=; exact (generated_state_input_41 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1267)) * Rinv) %% q = nth 0 generated_roots 41.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_41 ap) 41 1 (W16.of_int (-1267))
    Hi Hv Hm (generated_state_progress_41 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_42.

qed.

lemma generated_state_call_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_41 ap /\ base = W64.of_int 656 /\ zeta_0 = (W16.of_int (-1267)) ==>
    res = generated_state_42 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_41.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_41 ap) 656 1
    3301 (W16.of_int (-1267)) generated_valid_41 Hm (generated_state_input_41 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 672 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (672 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (672 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_42 : valid_base 672.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 42; smt().
qed.

lemma generated_twiddle_42 :
  in_qrange (W16.of_int (-1558)) /\ (coeff (W16.of_int (-1558)) * Rinv) %% q = 1257.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_42 ap) 672 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_42 ap) 42 1 _
    (generated_state_progress_42 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_42 ap Hinput)).
qed.

op generated_state_43 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_42 ap) 672 (W16.of_int (-1558)).

lemma generated_state_progress_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_43 ap) 43.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_42.
  have Hi : 0 <= 42 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 42).
  + rewrite /block /=; exact generated_valid_42.
  have Hcur : generated_block_input (generated_state_42 ap)
      (2 * block * 42) 1.
  + rewrite /block /=; exact (generated_state_input_42 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1558)) * Rinv) %% q = nth 0 generated_roots 42.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_42 ap) 42 1 (W16.of_int (-1558))
    Hi Hv Hm (generated_state_progress_42 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_43.

qed.

lemma generated_state_call_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_42 ap /\ base = W64.of_int 672 /\ zeta_0 = (W16.of_int (-1558)) ==>
    res = generated_state_43 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_42.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_42 ap) 672 1
    1257 (W16.of_int (-1558)) generated_valid_42 Hm (generated_state_input_42 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 688 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (688 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (688 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_43 : valid_base 688.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 43; smt().
qed.

lemma generated_twiddle_43 :
  in_qrange (W16.of_int (281)) /\ (coeff (W16.of_int (281)) * Rinv) %% q = 1950.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_43 ap) 688 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_43 ap) 43 1 _
    (generated_state_progress_43 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_43 ap Hinput)).
qed.

op generated_state_44 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_43 ap) 688 (W16.of_int (281)).

lemma generated_state_progress_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_44 ap) 44.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_43.
  have Hi : 0 <= 43 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 43).
  + rewrite /block /=; exact generated_valid_43.
  have Hcur : generated_block_input (generated_state_43 ap)
      (2 * block * 43) 1.
  + rewrite /block /=; exact (generated_state_input_43 ap Hinput).
  have Hr' : (coeff (W16.of_int (281)) * Rinv) %% q = nth 0 generated_roots 43.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_43 ap) 43 1 (W16.of_int (281))
    Hi Hv Hm (generated_state_progress_43 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_44.

qed.

lemma generated_state_call_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_43 ap /\ base = W64.of_int 688 /\ zeta_0 = (W16.of_int (281)) ==>
    res = generated_state_44 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_43.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_43 ap) 688 1
    1950 (W16.of_int (281)) generated_valid_43 Hm (generated_state_input_43 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 704 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (704 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (704 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_44 : valid_base 704.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 44; smt().
qed.

lemma generated_twiddle_44 :
  in_qrange (W16.of_int (-1464)) /\ (coeff (W16.of_int (-1464)) * Rinv) %% q = 2832.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_44 ap) 704 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_44 ap) 44 1 _
    (generated_state_progress_44 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_44 ap Hinput)).
qed.

op generated_state_45 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_44 ap) 704 (W16.of_int (-1464)).

lemma generated_state_progress_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_45 ap) 45.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_44.
  have Hi : 0 <= 44 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 44).
  + rewrite /block /=; exact generated_valid_44.
  have Hcur : generated_block_input (generated_state_44 ap)
      (2 * block * 44) 1.
  + rewrite /block /=; exact (generated_state_input_44 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1464)) * Rinv) %% q = nth 0 generated_roots 44.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_44 ap) 44 1 (W16.of_int (-1464))
    Hi Hv Hm (generated_state_progress_44 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_45.

qed.

lemma generated_state_call_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_44 ap /\ base = W64.of_int 704 /\ zeta_0 = (W16.of_int (-1464)) ==>
    res = generated_state_45 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_44.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_44 ap) 704 1
    2832 (W16.of_int (-1464)) generated_valid_44 Hm (generated_state_input_44 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 720 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (720 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (720 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_45 : valid_base 720.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 45; smt().
qed.

lemma generated_twiddle_45 :
  in_qrange (W16.of_int (-588)) /\ (coeff (W16.of_int (-588)) * Rinv) %% q = 4.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_45 ap) 720 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_45 ap) 45 1 _
    (generated_state_progress_45 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_45 ap Hinput)).
qed.

op generated_state_46 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_45 ap) 720 (W16.of_int (-588)).

lemma generated_state_progress_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_46 ap) 46.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_45.
  have Hi : 0 <= 45 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 45).
  + rewrite /block /=; exact generated_valid_45.
  have Hcur : generated_block_input (generated_state_45 ap)
      (2 * block * 45) 1.
  + rewrite /block /=; exact (generated_state_input_45 ap Hinput).
  have Hr' : (coeff (W16.of_int (-588)) * Rinv) %% q = nth 0 generated_roots 45.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_45 ap) 45 1 (W16.of_int (-588))
    Hi Hv Hm (generated_state_progress_45 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_46.

qed.

lemma generated_state_call_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_45 ap /\ base = W64.of_int 720 /\ zeta_0 = (W16.of_int (-588)) ==>
    res = generated_state_46 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_45.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_45 ap) 720 1
    4 (W16.of_int (-588)) generated_valid_45 Hm (generated_state_input_45 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 736 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (736 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (736 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_46 : valid_base 736.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 46; smt().
qed.

lemma generated_twiddle_46 :
  in_qrange (W16.of_int (1015)) /\ (coeff (W16.of_int (1015)) * Rinv) %% q = 2627.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_46 ap) 736 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_46 ap) 46 1 _
    (generated_state_progress_46 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_46 ap Hinput)).
qed.

op generated_state_47 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_46 ap) 736 (W16.of_int (1015)).

lemma generated_state_progress_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_47 ap) 47.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_46.
  have Hi : 0 <= 46 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 46).
  + rewrite /block /=; exact generated_valid_46.
  have Hcur : generated_block_input (generated_state_46 ap)
      (2 * block * 46) 1.
  + rewrite /block /=; exact (generated_state_input_46 ap Hinput).
  have Hr' : (coeff (W16.of_int (1015)) * Rinv) %% q = nth 0 generated_roots 46.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_46 ap) 46 1 (W16.of_int (1015))
    Hi Hv Hm (generated_state_progress_46 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_47.

qed.

lemma generated_state_call_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_46 ap /\ base = W64.of_int 736 /\ zeta_0 = (W16.of_int (1015)) ==>
    res = generated_state_47 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_46.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_46 ap) 736 1
    2627 (W16.of_int (1015)) generated_valid_46 Hm (generated_state_input_46 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 752 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (752 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (752 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_47 : valid_base 752.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 47; smt().
qed.

lemma generated_twiddle_47 :
  in_qrange (W16.of_int (436)) /\ (coeff (W16.of_int (436)) * Rinv) %% q = 3407.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_47 ap) 752 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_47 ap) 47 1 _
    (generated_state_progress_47 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_47 ap Hinput)).
qed.

op generated_state_48 (ap : W16.t Array768.t) =
  radix2_8_block_spec (generated_state_47 ap) 752 (W16.of_int (436)).

lemma generated_state_progress_48 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_48 ap) 48.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_47.
  have Hi : 0 <= 47 < 48 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 47).
  + rewrite /block /=; exact generated_valid_47.
  have Hcur : generated_block_input (generated_state_47 ap)
      (2 * block * 47) 1.
  + rewrite /block /=; exact (generated_state_input_47 ap Hinput).
  have Hr' : (coeff (W16.of_int (436)) * Rinv) %% q = nth 0 generated_roots 47.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_47 ap) 47 1 (W16.of_int (436))
    Hi Hv Hm (generated_state_progress_47 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_48.

qed.

lemma generated_state_call_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_8.M.__radix2_8_block :
    rp = generated_state_47 ap /\ base = W64.of_int 752 /\ zeta_0 = (W16.of_int (436)) ==>
    res = generated_state_48 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_47.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_47 ap) 752 1
    3407 (W16.of_int (436)) generated_valid_47 Hm (generated_state_input_47 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_stage_functional (rp0 : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input rp0 =>
  hoare [NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 : rp = rp0 ==> generated_stage rp0 res].
proof.
  move=> Hinput.
  have Hrun : hoare [NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 : rp = rp0 ==> res = generated_state_48 rp0].
  + proc.
    seq 1 : (rp = rp0); first by auto.
    call (generated_state_call_47 rp0 Hinput).
    call (generated_state_call_46 rp0 Hinput).
    call (generated_state_call_45 rp0 Hinput).
    call (generated_state_call_44 rp0 Hinput).
    call (generated_state_call_43 rp0 Hinput).
    call (generated_state_call_42 rp0 Hinput).
    call (generated_state_call_41 rp0 Hinput).
    call (generated_state_call_40 rp0 Hinput).
    call (generated_state_call_39 rp0 Hinput).
    call (generated_state_call_38 rp0 Hinput).
    call (generated_state_call_37 rp0 Hinput).
    call (generated_state_call_36 rp0 Hinput).
    call (generated_state_call_35 rp0 Hinput).
    call (generated_state_call_34 rp0 Hinput).
    call (generated_state_call_33 rp0 Hinput).
    call (generated_state_call_32 rp0 Hinput).
    call (generated_state_call_31 rp0 Hinput).
    call (generated_state_call_30 rp0 Hinput).
    call (generated_state_call_29 rp0 Hinput).
    call (generated_state_call_28 rp0 Hinput).
    call (generated_state_call_27 rp0 Hinput).
    call (generated_state_call_26 rp0 Hinput).
    call (generated_state_call_25 rp0 Hinput).
    call (generated_state_call_24 rp0 Hinput).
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
  exact (generated_state_progress_48 rp0 Hinput).
qed.

lemma generated_stage_lossless : islossless NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8.
proof.
  proc.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  call radix2_8_block_lossless.
  auto.
qed.

lemma generated_stage_total (rp0 : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input rp0 =>
  phoare [NTRUPlus768NTTRadix2_8.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 : rp = rp0 ==> generated_stage rp0 res] = 1%r.
proof.
  move=> Hinput.
  by conseq generated_stage_lossless (generated_stage_functional rp0 Hinput).
qed.

clone Radix2Buffer as Shared with
  type buffer <- W16.t Array768.t,
  op observe <- (fun (a:W16.t Array768.t) (i:int) => coeff a.[i]),
  op n <- 768,
  op q <- q,
  op bounded <- (fun (x:int) => -1728<=x<=1728).

lemma generated_stage_shared (ap rp:W16.t Array768.t) :
  generated_stage ap rp =>
  Shared.stage ap rp 8 48 (fun b => nth 0 generated_roots b).
proof.
by rewrite /generated_stage /generated_prefix /generated_pair
  /Shared.stage /Shared.prefix /Shared.pair /block.
qed.

lemma generated_stage_centered (ap rp:W16.t Array768.t) :
  generated_stage ap rp => NTRUMixedRadix2Adapter.centered_input rp.
proof.
move=> Hstage j Hj.
have Hb : 0<=j %/ 16<48 by smt(divz_ge0 ltz_divLR).
have Hr : 0<=j %% 16<16 by smt(modz_ge0 ltz_pmod).
have E := divz_eq j 16.
case (j %% 16<8) => Hside.
+ have H := Hstage (j %/ 16) Hb (j %% 16) _;
    first by rewrite /block; smt().
  move: H; rewrite /generated_pair /block /=; smt().
have H := Hstage (j %/ 16) Hb (j %% 16-8) _;
  first by rewrite /block; smt().
move: H; rewrite /generated_pair /block /=; smt().
qed.
