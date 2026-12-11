(* Generated from one radix-2 block/composition template. Existing word-prefix
   and machine-arithmetic helpers are reused. Whole-stage correctness is
   composed below from the generated block contract; no whole-NTT claim. *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import Array768 GenericSplit.
require import NTRUPlus768BasemulAlgebra NTRUPlus768NTTSchedule.
require import NTRUPlus768NTTRadix2_4Proof.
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


op generated_roots : int list = [22; 1709; 3182; 1108; 354; 1729; 2489; 858; 1221; 3239; 294; 2725; 2362; 892; 1588; 2678; 1022; 2394; 1053; 1188; 417; 2066; 3430; 1831; 1409; 1501; 1401; 251; 673; 582; 230; 3096; 1907; 1531; 2090; 3333; 1458; 1379; 2517; 1776; 400; 274; 1914; 32; 1408; 2209; 3142; 1772; 2702; 2162; 795; 631; 108; 3047; 2107; 1668; 1310; 2453; 910; 2179; 2537; 1444; 1129; 2692; 2011; 496; 790; 714; 303; 3267; 1398; 2375; 2715; 3329; 2361; 1600; 1260; 3283; 1535; 2175; 2281; 2928; 872; 1427; 562; 3116; 3346; 2534; 415; 25; 3455; 1416; 78; 88; 2482; 2357].
op generated_exponents : int list = [1; 145; 73; 217; 37; 181; 109; 253; 19; 163; 91; 235; 55; 199; 127; 271; 7; 151; 79; 223; 43; 187; 115; 259; 25; 169; 97; 241; 61; 205; 133; 277; 13; 157; 85; 229; 49; 193; 121; 265; 31; 175; 103; 247; 67; 211; 139; 283; 5; 149; 77; 221; 41; 185; 113; 257; 23; 167; 95; 239; 59; 203; 131; 275; 11; 155; 83; 227; 47; 191; 119; 263; 29; 173; 101; 245; 65; 209; 137; 281; 17; 161; 89; 233; 53; 197; 125; 269; 35; 179; 107; 251; 71; 215; 143; 287].
op generated_twiddles : int list = [223; 1138; -1059; -397; -183; 1655; 559; -1674; 277; 933; 1723; 437; -1514; 242; 1640; 432; -1583; 696; 774; 1671; 927; 514; 512; 489; 297; 601; 1473; 1130; 1322; 871; 760; 1212; -312; -352; 443; 943; 8; 1250; -100; 1660; -31; 1206; -1341; -1247; 444; 235; 1364; -1209; 361; 230; 673; 582; 1409; 1501; 1401; 251; 1022; -1063; 1053; 1188; 417; -1391; -27; -1626; 1685; -315; 1408; -1248; 400; 274; -1543; 32; -1550; 1531; -1367; -124; 1458; 1379; -940; -1681; 22; 1709; -275; 1108; 354; -1728; -968; 858; 1221; -218; 294; -732; -1095; 892; 1588; -779].
op generated_input_factors : int list = [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1].

lemma generated_schedule_certificate :
  generated_exponents = map zetas192_exp [96; 97; 98; 99; 100; 101; 102; 103; 104; 105; 106; 107; 108; 109; 110; 111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 121; 122; 123; 124; 125; 126; 127; 128; 129; 130; 131; 132; 133; 134; 135; 136; 137; 138; 139; 140; 141; 142; 143; 144; 145; 146; 147; 148; 149; 150; 151; 152; 153; 154; 155; 156; 157; 158; 159; 160; 161; 162; 163; 164; 165; 166; 167; 168; 169; 170; 171; 172; 173; 174; 175; 176; 177; 178; 179; 180; 181; 182; 183; 184; 185; 186; 187; 188; 189; 190; 191] /\
  generated_twiddles = map zetas192_coeff [96; 97; 98; 99; 100; 101; 102; 103; 104; 105; 106; 107; 108; 109; 110; 111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 121; 122; 123; 124; 125; 126; 127; 128; 129; 130; 131; 132; 133; 134; 135; 136; 137; 138; 139; 140; 141; 142; 143; 144; 145; 146; 147; 148; 149; 150; 151; 152; 153; 154; 155; 156; 157; 158; 159; 160; 161; 162; 163; 164; 165; 166; 167; 168; 169; 170; 171; 172; 173; 174; 175; 176; 177; 178; 179; 180; 181; 182; 183; 184; 185; 186; 187; 188; 189; 190; 191].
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
  generated_prefix ap (radix2_4_prefix_spec ap base upto z) base upto root.
proof.
  move=> Hvalid Hupto Hm Hinput Hz Hroot k Hk.
  have [Hbase Hend] := valid_base_bounds base Hvalid.
  have Hkblock : 0 <= k < block by smt().
  have [Hlo Hhi] := Hinput k Hkblock.
  have Hpair := step4_pair_algebra m z ap.[base+k]
    ap.[base+block+k] root Hm Hlo Hhi Hz Hroot.
  have E0 : (radix2_4_prefix_spec ap base upto z).[base+k] =
    (radix2_4_pair z ap.[base+k] ap.[base+block+k]).`1.
  + rewrite /radix2_4_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_4_pair_at; smt().
  have E1 : (radix2_4_prefix_spec ap base upto z).[base+block+k] =
    (radix2_4_pair z ap.[base+k] ap.[base+block+k]).`2.
  + rewrite /radix2_4_prefix_spec Array768.initiE 1:/#.
    by rewrite /radix2_4_pair_at; smt().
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
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_4_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root].
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  have [Hbase Hbound] := valid_base_bounds base0 Hvalid.
  proc.
  seq 3 :
    (rp = radix2_4_prefix_spec rp0 base0 0 z0 /\
     i = W64.of_int base0 /\
     stop = W64.of_int base0 + W64.of_int block /\
     zeta_0 = z0).
  + auto => />.
    rewrite radix2_4_prefix_zero 1:/# /block.
    smt().
  while (base0 <= W64.to_uint i <= base0 + block /\
         stop = W64.of_int base0 + W64.of_int block /\
         zeta_0 = z0 /\
         rp = radix2_4_prefix_spec rp0 base0 (W64.to_uint i - base0) z0 /\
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
    rewrite /radix2_4_block_spec.
    smt().
  inline NTRUPlus768NTTRadix2_4.M.__mul_i16
         NTRUPlus768NTTRadix2_4.M.__montgomery_reduce
         NTRUPlus768NTTRadix2_4.M.__barrett_reduce.
  auto => /> &hr Hi Hrp Hsem Hloop.
  rewrite W64.ultE /= in Hloop.
  rewrite (valid_base_stop_to_uint base0 Hvalid) in Hloop.
  have Hidx : 0 <= W64.to_uint i{hr} - base0 < block by smt().
  have Hcurri : W64.to_uint i{hr} = base0 + (W64.to_uint i{hr} - base0)
    by smt().
  have Hget0 :
      (radix2_4_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr}] = rp0.[W64.to_uint i{hr}].
  + have Hcurr :
        (radix2_4_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + (W64.to_uint i{hr} - base0)].
    + apply radix2_4_prefix_curr0; smt().
    move: Hcurr.
    by rewrite -Hcurri.
  have Hget1 :
      (radix2_4_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[W64.to_uint i{hr} + block] =
      rp0.[W64.to_uint i{hr} + block].
  + have Hcurr :
        (radix2_4_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
          .[base0 + block + (W64.to_uint i{hr} - base0)] =
        rp0.[base0 + block + (W64.to_uint i{hr} - base0)].
    + apply radix2_4_prefix_curr1; smt().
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
      (radix2_4_prefix_spec rp0 base0 (W64.to_uint i{hr} - base0) z0)
        .[base0 + (W64.to_uint i{hr} - base0) <-
          (radix2_4_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`1]
        .[base0 + block + (W64.to_uint i{hr} - base0) <-
          (radix2_4_pair_at rp0 base0 z0 (W64.to_uint i{hr} - base0)).`2] =
      radix2_4_prefix_spec rp0 base0
        ((W64.to_uint i{hr} - base0) + 1) z0.
  + apply radix2_4_prefix_step; smt().
  split.
  + rewrite W64.to_uintD_small /=; smt(W64.to_uint_cmp).
  rewrite Hnext.
  have Hfinal : forall (a : W16.t Array768.t),
    a = radix2_4_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 =>
    a = radix2_4_prefix_spec rp0 base0 ((W64.to_uint i{hr} - base0) + 1) z0 /\
    generated_prefix rp0 a base0 ((W64.to_uint i{hr} - base0) + 1) root.
  + move=> a ->; split; first done.
    apply (generated_prefix_sound rp0 base0 ((W64.to_uint i{hr} - base0) + 1)
      m root z0 Hvalid _ Hm Hinput Hz Hroot); smt().
  apply Hfinal.
  rewrite -Hstep.
  rewrite /radix2_4_pair_at /radix2_4_pair /radix2_4_mul /block.
  rewrite Hget0 Haddr Hget1.
  rewrite -Hcurri Hspec_addr.
  rewrite !radix2_4_truncate_sigext_sub !radix2_4_truncate_sigext_add.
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
  phoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = rp0 /\ base = W64.of_int base0 /\ zeta_0 = z0 ==>
    res = radix2_4_block_spec rp0 base0 z0 /\
    generated_prefix rp0 res base0 block root] = 1%r.
proof.
  move=> Hvalid Hm Hinput Hz Hroot.
  by conseq radix2_4_block_lossless
    (generated_block_functional rp0 base0 m root z0 Hvalid Hm Hinput Hz Hroot).
qed.

(* A processed prefix of blocks and the untouched suffix of the input. *)
op generated_progress (ap rp : W16.t Array768.t) (upto : int) : bool =
  (forall b, 0 <= b < upto =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b)) /\
  (forall j, 2 * block * upto <= j < 768 => rp.[j] = ap.[j]).

op generated_stage (ap rp : W16.t Array768.t) : bool =
  forall b, 0 <= b < 96 =>
    generated_prefix ap rp (2 * block * b) block (nth 0 generated_roots b).

lemma generated_progress_zero (ap : W16.t Array768.t) :
  generated_progress ap ap 0.
proof. rewrite /generated_progress; smt(). qed.

lemma generated_future_input
    (ap rp : W16.t Array768.t) (i m : int) :
  0 <= i < 96 =>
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
  0 <= i < 96 => valid_base (2 * block * i) => 0 < m <= 5 =>
  generated_progress ap rp i =>
  generated_block_input rp (2 * block * i) m => in_qrange z =>
  (coeff z * Rinv) %% q = nth 0 generated_roots i =>
  generated_progress ap
    (radix2_4_block_spec rp (2 * block * i) z) (i + 1).
proof.
  move=> Hi Hvalid Hm [Hdone Hsuffix] Hinput Hz Hroot.
  have B : block = 4 by rewrite /block.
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
      move: Hpair; rewrite /generated_pair /radix2_4_block_spec E0 E1.
      done.
    have Hold : 0 <= b < i by smt().
    have E0 : (radix2_4_block_spec rp (2 * block * i) z)
      .[2 * block * b + k] = rp.[2 * block * b + k].
    - apply step4_block_spec_far;
        smt().
    have E1 : (radix2_4_block_spec rp (2 * block * i) z)
      .[2 * block * b + block + k] = rp.[2 * block * b + block + k].
    - apply step4_block_spec_far;
        smt().
    rewrite /generated_pair E0 E1.
    exact (Hdone b Hold k Hk).
  move=> j Hj.
  have E : (radix2_4_block_spec rp (2 * block * i) z).[j] = rp.[j].
  + apply step4_block_spec_far;
      smt().
  rewrite E; apply Hsuffix; smt().
qed.

lemma generated_progress_complete (ap rp : W16.t Array768.t) :
  generated_progress ap rp 96 => generated_stage ap rp.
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
  in_qrange (W16.of_int (223)) /\ (coeff (W16.of_int (223)) * Rinv) %% q = 22.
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
  radix2_4_block_spec (generated_state_0 ap) 0 (W16.of_int (223)).

lemma generated_state_progress_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_1 ap) 1.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hi : 0 <= 0 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 0).
  + rewrite /block /=; exact generated_valid_0.
  have Hcur : generated_block_input (generated_state_0 ap)
      (2 * block * 0) 1.
  + rewrite /block /=; exact (generated_state_input_0 ap Hinput).
  have Hr' : (coeff (W16.of_int (223)) * Rinv) %% q = nth 0 generated_roots 0.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_0 ap) 0 1 (W16.of_int (223))
    Hi Hv Hm (generated_state_progress_0 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_1.

qed.

lemma generated_state_call_0 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_0 ap /\ base = W64.of_int 0 /\ zeta_0 = (W16.of_int (223)) ==>
    res = generated_state_1 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_0.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_0 ap) 0 1
    22 (W16.of_int (223)) generated_valid_0 Hm (generated_state_input_0 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 8 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (8 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (8 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_1 : valid_base 8.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 1; smt().
qed.

lemma generated_twiddle_1 :
  in_qrange (W16.of_int (1138)) /\ (coeff (W16.of_int (1138)) * Rinv) %% q = 1709.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_1 ap) 8 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_1 ap) 1 1 _
    (generated_state_progress_1 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_1 ap Hinput)).
qed.

op generated_state_2 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_1 ap) 8 (W16.of_int (1138)).

lemma generated_state_progress_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_2 ap) 2.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hi : 0 <= 1 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 1).
  + rewrite /block /=; exact generated_valid_1.
  have Hcur : generated_block_input (generated_state_1 ap)
      (2 * block * 1) 1.
  + rewrite /block /=; exact (generated_state_input_1 ap Hinput).
  have Hr' : (coeff (W16.of_int (1138)) * Rinv) %% q = nth 0 generated_roots 1.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_1 ap) 1 1 (W16.of_int (1138))
    Hi Hv Hm (generated_state_progress_1 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_2.

qed.

lemma generated_state_call_1 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_1 ap /\ base = W64.of_int 8 /\ zeta_0 = (W16.of_int (1138)) ==>
    res = generated_state_2 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_1.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_1 ap) 8 1
    1709 (W16.of_int (1138)) generated_valid_1 Hm (generated_state_input_1 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 16 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (16 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (16 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_2 : valid_base 16.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 2; smt().
qed.

lemma generated_twiddle_2 :
  in_qrange (W16.of_int (-1059)) /\ (coeff (W16.of_int (-1059)) * Rinv) %% q = 3182.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_2 ap) 16 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_2 ap) 2 1 _
    (generated_state_progress_2 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_2 ap Hinput)).
qed.

op generated_state_3 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_2 ap) 16 (W16.of_int (-1059)).

lemma generated_state_progress_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_3 ap) 3.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hi : 0 <= 2 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 2).
  + rewrite /block /=; exact generated_valid_2.
  have Hcur : generated_block_input (generated_state_2 ap)
      (2 * block * 2) 1.
  + rewrite /block /=; exact (generated_state_input_2 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1059)) * Rinv) %% q = nth 0 generated_roots 2.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_2 ap) 2 1 (W16.of_int (-1059))
    Hi Hv Hm (generated_state_progress_2 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_3.

qed.

lemma generated_state_call_2 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_2 ap /\ base = W64.of_int 16 /\ zeta_0 = (W16.of_int (-1059)) ==>
    res = generated_state_3 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_2.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_2 ap) 16 1
    3182 (W16.of_int (-1059)) generated_valid_2 Hm (generated_state_input_2 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 24 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (24 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (24 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_3 : valid_base 24.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 3; smt().
qed.

lemma generated_twiddle_3 :
  in_qrange (W16.of_int (-397)) /\ (coeff (W16.of_int (-397)) * Rinv) %% q = 1108.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_3 ap) 24 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_3 ap) 3 1 _
    (generated_state_progress_3 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_3 ap Hinput)).
qed.

op generated_state_4 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_3 ap) 24 (W16.of_int (-397)).

lemma generated_state_progress_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_4 ap) 4.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hi : 0 <= 3 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 3).
  + rewrite /block /=; exact generated_valid_3.
  have Hcur : generated_block_input (generated_state_3 ap)
      (2 * block * 3) 1.
  + rewrite /block /=; exact (generated_state_input_3 ap Hinput).
  have Hr' : (coeff (W16.of_int (-397)) * Rinv) %% q = nth 0 generated_roots 3.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_3 ap) 3 1 (W16.of_int (-397))
    Hi Hv Hm (generated_state_progress_3 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_4.

qed.

lemma generated_state_call_3 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_3 ap /\ base = W64.of_int 24 /\ zeta_0 = (W16.of_int (-397)) ==>
    res = generated_state_4 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_3.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_3 ap) 24 1
    1108 (W16.of_int (-397)) generated_valid_3 Hm (generated_state_input_3 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 32 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (32 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (32 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_4 : valid_base 32.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 4; smt().
qed.

lemma generated_twiddle_4 :
  in_qrange (W16.of_int (-183)) /\ (coeff (W16.of_int (-183)) * Rinv) %% q = 354.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_4 ap) 32 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_4 ap) 4 1 _
    (generated_state_progress_4 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_4 ap Hinput)).
qed.

op generated_state_5 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_4 ap) 32 (W16.of_int (-183)).

lemma generated_state_progress_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_5 ap) 5.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hi : 0 <= 4 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 4).
  + rewrite /block /=; exact generated_valid_4.
  have Hcur : generated_block_input (generated_state_4 ap)
      (2 * block * 4) 1.
  + rewrite /block /=; exact (generated_state_input_4 ap Hinput).
  have Hr' : (coeff (W16.of_int (-183)) * Rinv) %% q = nth 0 generated_roots 4.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_4 ap) 4 1 (W16.of_int (-183))
    Hi Hv Hm (generated_state_progress_4 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_5.

qed.

lemma generated_state_call_4 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_4 ap /\ base = W64.of_int 32 /\ zeta_0 = (W16.of_int (-183)) ==>
    res = generated_state_5 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_4.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_4 ap) 32 1
    354 (W16.of_int (-183)) generated_valid_4 Hm (generated_state_input_4 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 40 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (40 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (40 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_5 : valid_base 40.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 5; smt().
qed.

lemma generated_twiddle_5 :
  in_qrange (W16.of_int (1655)) /\ (coeff (W16.of_int (1655)) * Rinv) %% q = 1729.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_5 ap) 40 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_5 ap) 5 1 _
    (generated_state_progress_5 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_5 ap Hinput)).
qed.

op generated_state_6 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_5 ap) 40 (W16.of_int (1655)).

lemma generated_state_progress_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_6 ap) 6.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hi : 0 <= 5 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 5).
  + rewrite /block /=; exact generated_valid_5.
  have Hcur : generated_block_input (generated_state_5 ap)
      (2 * block * 5) 1.
  + rewrite /block /=; exact (generated_state_input_5 ap Hinput).
  have Hr' : (coeff (W16.of_int (1655)) * Rinv) %% q = nth 0 generated_roots 5.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_5 ap) 5 1 (W16.of_int (1655))
    Hi Hv Hm (generated_state_progress_5 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_6.

qed.

lemma generated_state_call_5 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_5 ap /\ base = W64.of_int 40 /\ zeta_0 = (W16.of_int (1655)) ==>
    res = generated_state_6 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_5.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_5 ap) 40 1
    1729 (W16.of_int (1655)) generated_valid_5 Hm (generated_state_input_5 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 48 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (48 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (48 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_6 : valid_base 48.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 6; smt().
qed.

lemma generated_twiddle_6 :
  in_qrange (W16.of_int (559)) /\ (coeff (W16.of_int (559)) * Rinv) %% q = 2489.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_6 ap) 48 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_6 ap) 6 1 _
    (generated_state_progress_6 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_6 ap Hinput)).
qed.

op generated_state_7 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_6 ap) 48 (W16.of_int (559)).

lemma generated_state_progress_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_7 ap) 7.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hi : 0 <= 6 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 6).
  + rewrite /block /=; exact generated_valid_6.
  have Hcur : generated_block_input (generated_state_6 ap)
      (2 * block * 6) 1.
  + rewrite /block /=; exact (generated_state_input_6 ap Hinput).
  have Hr' : (coeff (W16.of_int (559)) * Rinv) %% q = nth 0 generated_roots 6.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_6 ap) 6 1 (W16.of_int (559))
    Hi Hv Hm (generated_state_progress_6 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_7.

qed.

lemma generated_state_call_6 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_6 ap /\ base = W64.of_int 48 /\ zeta_0 = (W16.of_int (559)) ==>
    res = generated_state_7 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_6.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_6 ap) 48 1
    2489 (W16.of_int (559)) generated_valid_6 Hm (generated_state_input_6 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 56 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (56 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (56 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_7 : valid_base 56.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 7; smt().
qed.

lemma generated_twiddle_7 :
  in_qrange (W16.of_int (-1674)) /\ (coeff (W16.of_int (-1674)) * Rinv) %% q = 858.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_7 ap) 56 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_7 ap) 7 1 _
    (generated_state_progress_7 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_7 ap Hinput)).
qed.

op generated_state_8 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_7 ap) 56 (W16.of_int (-1674)).

lemma generated_state_progress_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_8 ap) 8.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hi : 0 <= 7 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 7).
  + rewrite /block /=; exact generated_valid_7.
  have Hcur : generated_block_input (generated_state_7 ap)
      (2 * block * 7) 1.
  + rewrite /block /=; exact (generated_state_input_7 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1674)) * Rinv) %% q = nth 0 generated_roots 7.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_7 ap) 7 1 (W16.of_int (-1674))
    Hi Hv Hm (generated_state_progress_7 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_8.

qed.

lemma generated_state_call_7 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_7 ap /\ base = W64.of_int 56 /\ zeta_0 = (W16.of_int (-1674)) ==>
    res = generated_state_8 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_7.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_7 ap) 56 1
    858 (W16.of_int (-1674)) generated_valid_7 Hm (generated_state_input_7 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 64 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (64 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (64 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_8 : valid_base 64.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 8; smt().
qed.

lemma generated_twiddle_8 :
  in_qrange (W16.of_int (277)) /\ (coeff (W16.of_int (277)) * Rinv) %% q = 1221.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_8 ap) 64 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_8 ap) 8 1 _
    (generated_state_progress_8 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_8 ap Hinput)).
qed.

op generated_state_9 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_8 ap) 64 (W16.of_int (277)).

lemma generated_state_progress_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_9 ap) 9.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hi : 0 <= 8 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 8).
  + rewrite /block /=; exact generated_valid_8.
  have Hcur : generated_block_input (generated_state_8 ap)
      (2 * block * 8) 1.
  + rewrite /block /=; exact (generated_state_input_8 ap Hinput).
  have Hr' : (coeff (W16.of_int (277)) * Rinv) %% q = nth 0 generated_roots 8.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_8 ap) 8 1 (W16.of_int (277))
    Hi Hv Hm (generated_state_progress_8 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_9.

qed.

lemma generated_state_call_8 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_8 ap /\ base = W64.of_int 64 /\ zeta_0 = (W16.of_int (277)) ==>
    res = generated_state_9 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_8.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_8 ap) 64 1
    1221 (W16.of_int (277)) generated_valid_8 Hm (generated_state_input_8 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 72 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (72 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (72 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_9 : valid_base 72.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 9; smt().
qed.

lemma generated_twiddle_9 :
  in_qrange (W16.of_int (933)) /\ (coeff (W16.of_int (933)) * Rinv) %% q = 3239.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_9 ap) 72 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_9 ap) 9 1 _
    (generated_state_progress_9 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_9 ap Hinput)).
qed.

op generated_state_10 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_9 ap) 72 (W16.of_int (933)).

lemma generated_state_progress_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_10 ap) 10.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hi : 0 <= 9 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 9).
  + rewrite /block /=; exact generated_valid_9.
  have Hcur : generated_block_input (generated_state_9 ap)
      (2 * block * 9) 1.
  + rewrite /block /=; exact (generated_state_input_9 ap Hinput).
  have Hr' : (coeff (W16.of_int (933)) * Rinv) %% q = nth 0 generated_roots 9.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_9 ap) 9 1 (W16.of_int (933))
    Hi Hv Hm (generated_state_progress_9 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_10.

qed.

lemma generated_state_call_9 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_9 ap /\ base = W64.of_int 72 /\ zeta_0 = (W16.of_int (933)) ==>
    res = generated_state_10 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_9.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_9 ap) 72 1
    3239 (W16.of_int (933)) generated_valid_9 Hm (generated_state_input_9 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 80 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (80 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (80 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_10 : valid_base 80.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 10; smt().
qed.

lemma generated_twiddle_10 :
  in_qrange (W16.of_int (1723)) /\ (coeff (W16.of_int (1723)) * Rinv) %% q = 294.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_10 ap) 80 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_10 ap) 10 1 _
    (generated_state_progress_10 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_10 ap Hinput)).
qed.

op generated_state_11 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_10 ap) 80 (W16.of_int (1723)).

lemma generated_state_progress_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_11 ap) 11.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hi : 0 <= 10 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 10).
  + rewrite /block /=; exact generated_valid_10.
  have Hcur : generated_block_input (generated_state_10 ap)
      (2 * block * 10) 1.
  + rewrite /block /=; exact (generated_state_input_10 ap Hinput).
  have Hr' : (coeff (W16.of_int (1723)) * Rinv) %% q = nth 0 generated_roots 10.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_10 ap) 10 1 (W16.of_int (1723))
    Hi Hv Hm (generated_state_progress_10 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_11.

qed.

lemma generated_state_call_10 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_10 ap /\ base = W64.of_int 80 /\ zeta_0 = (W16.of_int (1723)) ==>
    res = generated_state_11 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_10.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_10 ap) 80 1
    294 (W16.of_int (1723)) generated_valid_10 Hm (generated_state_input_10 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 88 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (88 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (88 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_11 : valid_base 88.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 11; smt().
qed.

lemma generated_twiddle_11 :
  in_qrange (W16.of_int (437)) /\ (coeff (W16.of_int (437)) * Rinv) %% q = 2725.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_11 ap) 88 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_11 ap) 11 1 _
    (generated_state_progress_11 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_11 ap Hinput)).
qed.

op generated_state_12 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_11 ap) 88 (W16.of_int (437)).

lemma generated_state_progress_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_12 ap) 12.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hi : 0 <= 11 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 11).
  + rewrite /block /=; exact generated_valid_11.
  have Hcur : generated_block_input (generated_state_11 ap)
      (2 * block * 11) 1.
  + rewrite /block /=; exact (generated_state_input_11 ap Hinput).
  have Hr' : (coeff (W16.of_int (437)) * Rinv) %% q = nth 0 generated_roots 11.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_11 ap) 11 1 (W16.of_int (437))
    Hi Hv Hm (generated_state_progress_11 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_12.

qed.

lemma generated_state_call_11 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_11 ap /\ base = W64.of_int 88 /\ zeta_0 = (W16.of_int (437)) ==>
    res = generated_state_12 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_11.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_11 ap) 88 1
    2725 (W16.of_int (437)) generated_valid_11 Hm (generated_state_input_11 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 96 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (96 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (96 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_12 : valid_base 96.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 12; smt().
qed.

lemma generated_twiddle_12 :
  in_qrange (W16.of_int (-1514)) /\ (coeff (W16.of_int (-1514)) * Rinv) %% q = 2362.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_12 ap) 96 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_12 ap) 12 1 _
    (generated_state_progress_12 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_12 ap Hinput)).
qed.

op generated_state_13 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_12 ap) 96 (W16.of_int (-1514)).

lemma generated_state_progress_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_13 ap) 13.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_12.
  have Hi : 0 <= 12 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 12).
  + rewrite /block /=; exact generated_valid_12.
  have Hcur : generated_block_input (generated_state_12 ap)
      (2 * block * 12) 1.
  + rewrite /block /=; exact (generated_state_input_12 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1514)) * Rinv) %% q = nth 0 generated_roots 12.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_12 ap) 12 1 (W16.of_int (-1514))
    Hi Hv Hm (generated_state_progress_12 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_13.

qed.

lemma generated_state_call_12 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_12 ap /\ base = W64.of_int 96 /\ zeta_0 = (W16.of_int (-1514)) ==>
    res = generated_state_13 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_12.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_12 ap) 96 1
    2362 (W16.of_int (-1514)) generated_valid_12 Hm (generated_state_input_12 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 104 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (104 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (104 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_13 : valid_base 104.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 13; smt().
qed.

lemma generated_twiddle_13 :
  in_qrange (W16.of_int (242)) /\ (coeff (W16.of_int (242)) * Rinv) %% q = 892.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_13 ap) 104 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_13 ap) 13 1 _
    (generated_state_progress_13 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_13 ap Hinput)).
qed.

op generated_state_14 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_13 ap) 104 (W16.of_int (242)).

lemma generated_state_progress_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_14 ap) 14.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_13.
  have Hi : 0 <= 13 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 13).
  + rewrite /block /=; exact generated_valid_13.
  have Hcur : generated_block_input (generated_state_13 ap)
      (2 * block * 13) 1.
  + rewrite /block /=; exact (generated_state_input_13 ap Hinput).
  have Hr' : (coeff (W16.of_int (242)) * Rinv) %% q = nth 0 generated_roots 13.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_13 ap) 13 1 (W16.of_int (242))
    Hi Hv Hm (generated_state_progress_13 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_14.

qed.

lemma generated_state_call_13 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_13 ap /\ base = W64.of_int 104 /\ zeta_0 = (W16.of_int (242)) ==>
    res = generated_state_14 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_13.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_13 ap) 104 1
    892 (W16.of_int (242)) generated_valid_13 Hm (generated_state_input_13 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 112 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (112 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (112 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_14 : valid_base 112.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 14; smt().
qed.

lemma generated_twiddle_14 :
  in_qrange (W16.of_int (1640)) /\ (coeff (W16.of_int (1640)) * Rinv) %% q = 1588.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_14 ap) 112 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_14 ap) 14 1 _
    (generated_state_progress_14 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_14 ap Hinput)).
qed.

op generated_state_15 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_14 ap) 112 (W16.of_int (1640)).

lemma generated_state_progress_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_15 ap) 15.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_14.
  have Hi : 0 <= 14 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 14).
  + rewrite /block /=; exact generated_valid_14.
  have Hcur : generated_block_input (generated_state_14 ap)
      (2 * block * 14) 1.
  + rewrite /block /=; exact (generated_state_input_14 ap Hinput).
  have Hr' : (coeff (W16.of_int (1640)) * Rinv) %% q = nth 0 generated_roots 14.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_14 ap) 14 1 (W16.of_int (1640))
    Hi Hv Hm (generated_state_progress_14 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_15.

qed.

lemma generated_state_call_14 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_14 ap /\ base = W64.of_int 112 /\ zeta_0 = (W16.of_int (1640)) ==>
    res = generated_state_15 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_14.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_14 ap) 112 1
    1588 (W16.of_int (1640)) generated_valid_14 Hm (generated_state_input_14 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 120 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (120 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (120 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_15 : valid_base 120.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 15; smt().
qed.

lemma generated_twiddle_15 :
  in_qrange (W16.of_int (432)) /\ (coeff (W16.of_int (432)) * Rinv) %% q = 2678.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_15 ap) 120 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_15 ap) 15 1 _
    (generated_state_progress_15 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_15 ap Hinput)).
qed.

op generated_state_16 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_15 ap) 120 (W16.of_int (432)).

lemma generated_state_progress_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_16 ap) 16.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_15.
  have Hi : 0 <= 15 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 15).
  + rewrite /block /=; exact generated_valid_15.
  have Hcur : generated_block_input (generated_state_15 ap)
      (2 * block * 15) 1.
  + rewrite /block /=; exact (generated_state_input_15 ap Hinput).
  have Hr' : (coeff (W16.of_int (432)) * Rinv) %% q = nth 0 generated_roots 15.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_15 ap) 15 1 (W16.of_int (432))
    Hi Hv Hm (generated_state_progress_15 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_16.

qed.

lemma generated_state_call_15 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_15 ap /\ base = W64.of_int 120 /\ zeta_0 = (W16.of_int (432)) ==>
    res = generated_state_16 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_15.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_15 ap) 120 1
    2678 (W16.of_int (432)) generated_valid_15 Hm (generated_state_input_15 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 128 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (128 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (128 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_16 : valid_base 128.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 16; smt().
qed.

lemma generated_twiddle_16 :
  in_qrange (W16.of_int (-1583)) /\ (coeff (W16.of_int (-1583)) * Rinv) %% q = 1022.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_16 ap) 128 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_16 ap) 16 1 _
    (generated_state_progress_16 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_16 ap Hinput)).
qed.

op generated_state_17 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_16 ap) 128 (W16.of_int (-1583)).

lemma generated_state_progress_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_17 ap) 17.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_16.
  have Hi : 0 <= 16 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 16).
  + rewrite /block /=; exact generated_valid_16.
  have Hcur : generated_block_input (generated_state_16 ap)
      (2 * block * 16) 1.
  + rewrite /block /=; exact (generated_state_input_16 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1583)) * Rinv) %% q = nth 0 generated_roots 16.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_16 ap) 16 1 (W16.of_int (-1583))
    Hi Hv Hm (generated_state_progress_16 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_17.

qed.

lemma generated_state_call_16 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_16 ap /\ base = W64.of_int 128 /\ zeta_0 = (W16.of_int (-1583)) ==>
    res = generated_state_17 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_16.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_16 ap) 128 1
    1022 (W16.of_int (-1583)) generated_valid_16 Hm (generated_state_input_16 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 136 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (136 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (136 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_17 : valid_base 136.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 17; smt().
qed.

lemma generated_twiddle_17 :
  in_qrange (W16.of_int (696)) /\ (coeff (W16.of_int (696)) * Rinv) %% q = 2394.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_17 ap) 136 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_17 ap) 17 1 _
    (generated_state_progress_17 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_17 ap Hinput)).
qed.

op generated_state_18 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_17 ap) 136 (W16.of_int (696)).

lemma generated_state_progress_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_18 ap) 18.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_17.
  have Hi : 0 <= 17 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 17).
  + rewrite /block /=; exact generated_valid_17.
  have Hcur : generated_block_input (generated_state_17 ap)
      (2 * block * 17) 1.
  + rewrite /block /=; exact (generated_state_input_17 ap Hinput).
  have Hr' : (coeff (W16.of_int (696)) * Rinv) %% q = nth 0 generated_roots 17.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_17 ap) 17 1 (W16.of_int (696))
    Hi Hv Hm (generated_state_progress_17 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_18.

qed.

lemma generated_state_call_17 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_17 ap /\ base = W64.of_int 136 /\ zeta_0 = (W16.of_int (696)) ==>
    res = generated_state_18 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_17.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_17 ap) 136 1
    2394 (W16.of_int (696)) generated_valid_17 Hm (generated_state_input_17 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 144 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (144 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (144 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_18 : valid_base 144.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 18; smt().
qed.

lemma generated_twiddle_18 :
  in_qrange (W16.of_int (774)) /\ (coeff (W16.of_int (774)) * Rinv) %% q = 1053.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_18 ap) 144 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_18 ap) 18 1 _
    (generated_state_progress_18 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_18 ap Hinput)).
qed.

op generated_state_19 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_18 ap) 144 (W16.of_int (774)).

lemma generated_state_progress_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_19 ap) 19.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_18.
  have Hi : 0 <= 18 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 18).
  + rewrite /block /=; exact generated_valid_18.
  have Hcur : generated_block_input (generated_state_18 ap)
      (2 * block * 18) 1.
  + rewrite /block /=; exact (generated_state_input_18 ap Hinput).
  have Hr' : (coeff (W16.of_int (774)) * Rinv) %% q = nth 0 generated_roots 18.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_18 ap) 18 1 (W16.of_int (774))
    Hi Hv Hm (generated_state_progress_18 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_19.

qed.

lemma generated_state_call_18 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_18 ap /\ base = W64.of_int 144 /\ zeta_0 = (W16.of_int (774)) ==>
    res = generated_state_19 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_18.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_18 ap) 144 1
    1053 (W16.of_int (774)) generated_valid_18 Hm (generated_state_input_18 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 152 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (152 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (152 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_19 : valid_base 152.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 19; smt().
qed.

lemma generated_twiddle_19 :
  in_qrange (W16.of_int (1671)) /\ (coeff (W16.of_int (1671)) * Rinv) %% q = 1188.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_19 ap) 152 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_19 ap) 19 1 _
    (generated_state_progress_19 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_19 ap Hinput)).
qed.

op generated_state_20 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_19 ap) 152 (W16.of_int (1671)).

lemma generated_state_progress_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_20 ap) 20.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_19.
  have Hi : 0 <= 19 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 19).
  + rewrite /block /=; exact generated_valid_19.
  have Hcur : generated_block_input (generated_state_19 ap)
      (2 * block * 19) 1.
  + rewrite /block /=; exact (generated_state_input_19 ap Hinput).
  have Hr' : (coeff (W16.of_int (1671)) * Rinv) %% q = nth 0 generated_roots 19.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_19 ap) 19 1 (W16.of_int (1671))
    Hi Hv Hm (generated_state_progress_19 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_20.

qed.

lemma generated_state_call_19 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_19 ap /\ base = W64.of_int 152 /\ zeta_0 = (W16.of_int (1671)) ==>
    res = generated_state_20 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_19.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_19 ap) 152 1
    1188 (W16.of_int (1671)) generated_valid_19 Hm (generated_state_input_19 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 160 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (160 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (160 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_20 : valid_base 160.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 20; smt().
qed.

lemma generated_twiddle_20 :
  in_qrange (W16.of_int (927)) /\ (coeff (W16.of_int (927)) * Rinv) %% q = 417.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_20 ap) 160 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_20 ap) 20 1 _
    (generated_state_progress_20 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_20 ap Hinput)).
qed.

op generated_state_21 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_20 ap) 160 (W16.of_int (927)).

lemma generated_state_progress_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_21 ap) 21.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_20.
  have Hi : 0 <= 20 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 20).
  + rewrite /block /=; exact generated_valid_20.
  have Hcur : generated_block_input (generated_state_20 ap)
      (2 * block * 20) 1.
  + rewrite /block /=; exact (generated_state_input_20 ap Hinput).
  have Hr' : (coeff (W16.of_int (927)) * Rinv) %% q = nth 0 generated_roots 20.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_20 ap) 20 1 (W16.of_int (927))
    Hi Hv Hm (generated_state_progress_20 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_21.

qed.

lemma generated_state_call_20 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_20 ap /\ base = W64.of_int 160 /\ zeta_0 = (W16.of_int (927)) ==>
    res = generated_state_21 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_20.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_20 ap) 160 1
    417 (W16.of_int (927)) generated_valid_20 Hm (generated_state_input_20 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 168 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (168 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (168 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_21 : valid_base 168.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 21; smt().
qed.

lemma generated_twiddle_21 :
  in_qrange (W16.of_int (514)) /\ (coeff (W16.of_int (514)) * Rinv) %% q = 2066.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_21 ap) 168 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_21 ap) 21 1 _
    (generated_state_progress_21 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_21 ap Hinput)).
qed.

op generated_state_22 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_21 ap) 168 (W16.of_int (514)).

lemma generated_state_progress_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_22 ap) 22.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_21.
  have Hi : 0 <= 21 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 21).
  + rewrite /block /=; exact generated_valid_21.
  have Hcur : generated_block_input (generated_state_21 ap)
      (2 * block * 21) 1.
  + rewrite /block /=; exact (generated_state_input_21 ap Hinput).
  have Hr' : (coeff (W16.of_int (514)) * Rinv) %% q = nth 0 generated_roots 21.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_21 ap) 21 1 (W16.of_int (514))
    Hi Hv Hm (generated_state_progress_21 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_22.

qed.

lemma generated_state_call_21 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_21 ap /\ base = W64.of_int 168 /\ zeta_0 = (W16.of_int (514)) ==>
    res = generated_state_22 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_21.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_21 ap) 168 1
    2066 (W16.of_int (514)) generated_valid_21 Hm (generated_state_input_21 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 176 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (176 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (176 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_22 : valid_base 176.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 22; smt().
qed.

lemma generated_twiddle_22 :
  in_qrange (W16.of_int (512)) /\ (coeff (W16.of_int (512)) * Rinv) %% q = 3430.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_22 ap) 176 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_22 ap) 22 1 _
    (generated_state_progress_22 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_22 ap Hinput)).
qed.

op generated_state_23 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_22 ap) 176 (W16.of_int (512)).

lemma generated_state_progress_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_23 ap) 23.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_22.
  have Hi : 0 <= 22 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 22).
  + rewrite /block /=; exact generated_valid_22.
  have Hcur : generated_block_input (generated_state_22 ap)
      (2 * block * 22) 1.
  + rewrite /block /=; exact (generated_state_input_22 ap Hinput).
  have Hr' : (coeff (W16.of_int (512)) * Rinv) %% q = nth 0 generated_roots 22.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_22 ap) 22 1 (W16.of_int (512))
    Hi Hv Hm (generated_state_progress_22 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_23.

qed.

lemma generated_state_call_22 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_22 ap /\ base = W64.of_int 176 /\ zeta_0 = (W16.of_int (512)) ==>
    res = generated_state_23 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_22.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_22 ap) 176 1
    3430 (W16.of_int (512)) generated_valid_22 Hm (generated_state_input_22 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 184 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (184 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (184 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_23 : valid_base 184.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 23; smt().
qed.

lemma generated_twiddle_23 :
  in_qrange (W16.of_int (489)) /\ (coeff (W16.of_int (489)) * Rinv) %% q = 1831.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_23 ap) 184 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_23 ap) 23 1 _
    (generated_state_progress_23 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_23 ap Hinput)).
qed.

op generated_state_24 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_23 ap) 184 (W16.of_int (489)).

lemma generated_state_progress_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_24 ap) 24.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_23.
  have Hi : 0 <= 23 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 23).
  + rewrite /block /=; exact generated_valid_23.
  have Hcur : generated_block_input (generated_state_23 ap)
      (2 * block * 23) 1.
  + rewrite /block /=; exact (generated_state_input_23 ap Hinput).
  have Hr' : (coeff (W16.of_int (489)) * Rinv) %% q = nth 0 generated_roots 23.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_23 ap) 23 1 (W16.of_int (489))
    Hi Hv Hm (generated_state_progress_23 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_24.

qed.

lemma generated_state_call_23 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_23 ap /\ base = W64.of_int 184 /\ zeta_0 = (W16.of_int (489)) ==>
    res = generated_state_24 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_23.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_23 ap) 184 1
    1831 (W16.of_int (489)) generated_valid_23 Hm (generated_state_input_23 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 192 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (192 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (192 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_24 : valid_base 192.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 24; smt().
qed.

lemma generated_twiddle_24 :
  in_qrange (W16.of_int (297)) /\ (coeff (W16.of_int (297)) * Rinv) %% q = 1409.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_24 ap) 192 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_24 ap) 24 1 _
    (generated_state_progress_24 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_24 ap Hinput)).
qed.

op generated_state_25 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_24 ap) 192 (W16.of_int (297)).

lemma generated_state_progress_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_25 ap) 25.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_24.
  have Hi : 0 <= 24 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 24).
  + rewrite /block /=; exact generated_valid_24.
  have Hcur : generated_block_input (generated_state_24 ap)
      (2 * block * 24) 1.
  + rewrite /block /=; exact (generated_state_input_24 ap Hinput).
  have Hr' : (coeff (W16.of_int (297)) * Rinv) %% q = nth 0 generated_roots 24.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_24 ap) 24 1 (W16.of_int (297))
    Hi Hv Hm (generated_state_progress_24 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_25.

qed.

lemma generated_state_call_24 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_24 ap /\ base = W64.of_int 192 /\ zeta_0 = (W16.of_int (297)) ==>
    res = generated_state_25 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_24.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_24 ap) 192 1
    1409 (W16.of_int (297)) generated_valid_24 Hm (generated_state_input_24 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 200 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (200 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (200 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_25 : valid_base 200.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 25; smt().
qed.

lemma generated_twiddle_25 :
  in_qrange (W16.of_int (601)) /\ (coeff (W16.of_int (601)) * Rinv) %% q = 1501.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_25 ap) 200 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_25 ap) 25 1 _
    (generated_state_progress_25 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_25 ap Hinput)).
qed.

op generated_state_26 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_25 ap) 200 (W16.of_int (601)).

lemma generated_state_progress_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_26 ap) 26.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_25.
  have Hi : 0 <= 25 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 25).
  + rewrite /block /=; exact generated_valid_25.
  have Hcur : generated_block_input (generated_state_25 ap)
      (2 * block * 25) 1.
  + rewrite /block /=; exact (generated_state_input_25 ap Hinput).
  have Hr' : (coeff (W16.of_int (601)) * Rinv) %% q = nth 0 generated_roots 25.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_25 ap) 25 1 (W16.of_int (601))
    Hi Hv Hm (generated_state_progress_25 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_26.

qed.

lemma generated_state_call_25 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_25 ap /\ base = W64.of_int 200 /\ zeta_0 = (W16.of_int (601)) ==>
    res = generated_state_26 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_25.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_25 ap) 200 1
    1501 (W16.of_int (601)) generated_valid_25 Hm (generated_state_input_25 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 208 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (208 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (208 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_26 : valid_base 208.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 26; smt().
qed.

lemma generated_twiddle_26 :
  in_qrange (W16.of_int (1473)) /\ (coeff (W16.of_int (1473)) * Rinv) %% q = 1401.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_26 ap) 208 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_26 ap) 26 1 _
    (generated_state_progress_26 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_26 ap Hinput)).
qed.

op generated_state_27 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_26 ap) 208 (W16.of_int (1473)).

lemma generated_state_progress_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_27 ap) 27.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_26.
  have Hi : 0 <= 26 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 26).
  + rewrite /block /=; exact generated_valid_26.
  have Hcur : generated_block_input (generated_state_26 ap)
      (2 * block * 26) 1.
  + rewrite /block /=; exact (generated_state_input_26 ap Hinput).
  have Hr' : (coeff (W16.of_int (1473)) * Rinv) %% q = nth 0 generated_roots 26.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_26 ap) 26 1 (W16.of_int (1473))
    Hi Hv Hm (generated_state_progress_26 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_27.

qed.

lemma generated_state_call_26 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_26 ap /\ base = W64.of_int 208 /\ zeta_0 = (W16.of_int (1473)) ==>
    res = generated_state_27 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_26.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_26 ap) 208 1
    1401 (W16.of_int (1473)) generated_valid_26 Hm (generated_state_input_26 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 216 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (216 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (216 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_27 : valid_base 216.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 27; smt().
qed.

lemma generated_twiddle_27 :
  in_qrange (W16.of_int (1130)) /\ (coeff (W16.of_int (1130)) * Rinv) %% q = 251.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_27 ap) 216 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_27 ap) 27 1 _
    (generated_state_progress_27 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_27 ap Hinput)).
qed.

op generated_state_28 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_27 ap) 216 (W16.of_int (1130)).

lemma generated_state_progress_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_28 ap) 28.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_27.
  have Hi : 0 <= 27 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 27).
  + rewrite /block /=; exact generated_valid_27.
  have Hcur : generated_block_input (generated_state_27 ap)
      (2 * block * 27) 1.
  + rewrite /block /=; exact (generated_state_input_27 ap Hinput).
  have Hr' : (coeff (W16.of_int (1130)) * Rinv) %% q = nth 0 generated_roots 27.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_27 ap) 27 1 (W16.of_int (1130))
    Hi Hv Hm (generated_state_progress_27 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_28.

qed.

lemma generated_state_call_27 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_27 ap /\ base = W64.of_int 216 /\ zeta_0 = (W16.of_int (1130)) ==>
    res = generated_state_28 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_27.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_27 ap) 216 1
    251 (W16.of_int (1130)) generated_valid_27 Hm (generated_state_input_27 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 224 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (224 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (224 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_28 : valid_base 224.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 28; smt().
qed.

lemma generated_twiddle_28 :
  in_qrange (W16.of_int (1322)) /\ (coeff (W16.of_int (1322)) * Rinv) %% q = 673.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_28 ap) 224 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_28 ap) 28 1 _
    (generated_state_progress_28 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_28 ap Hinput)).
qed.

op generated_state_29 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_28 ap) 224 (W16.of_int (1322)).

lemma generated_state_progress_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_29 ap) 29.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_28.
  have Hi : 0 <= 28 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 28).
  + rewrite /block /=; exact generated_valid_28.
  have Hcur : generated_block_input (generated_state_28 ap)
      (2 * block * 28) 1.
  + rewrite /block /=; exact (generated_state_input_28 ap Hinput).
  have Hr' : (coeff (W16.of_int (1322)) * Rinv) %% q = nth 0 generated_roots 28.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_28 ap) 28 1 (W16.of_int (1322))
    Hi Hv Hm (generated_state_progress_28 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_29.

qed.

lemma generated_state_call_28 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_28 ap /\ base = W64.of_int 224 /\ zeta_0 = (W16.of_int (1322)) ==>
    res = generated_state_29 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_28.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_28 ap) 224 1
    673 (W16.of_int (1322)) generated_valid_28 Hm (generated_state_input_28 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 232 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (232 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (232 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_29 : valid_base 232.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 29; smt().
qed.

lemma generated_twiddle_29 :
  in_qrange (W16.of_int (871)) /\ (coeff (W16.of_int (871)) * Rinv) %% q = 582.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_29 ap) 232 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_29 ap) 29 1 _
    (generated_state_progress_29 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_29 ap Hinput)).
qed.

op generated_state_30 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_29 ap) 232 (W16.of_int (871)).

lemma generated_state_progress_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_30 ap) 30.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_29.
  have Hi : 0 <= 29 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 29).
  + rewrite /block /=; exact generated_valid_29.
  have Hcur : generated_block_input (generated_state_29 ap)
      (2 * block * 29) 1.
  + rewrite /block /=; exact (generated_state_input_29 ap Hinput).
  have Hr' : (coeff (W16.of_int (871)) * Rinv) %% q = nth 0 generated_roots 29.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_29 ap) 29 1 (W16.of_int (871))
    Hi Hv Hm (generated_state_progress_29 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_30.

qed.

lemma generated_state_call_29 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_29 ap /\ base = W64.of_int 232 /\ zeta_0 = (W16.of_int (871)) ==>
    res = generated_state_30 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_29.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_29 ap) 232 1
    582 (W16.of_int (871)) generated_valid_29 Hm (generated_state_input_29 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 240 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (240 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (240 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_30 : valid_base 240.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 30; smt().
qed.

lemma generated_twiddle_30 :
  in_qrange (W16.of_int (760)) /\ (coeff (W16.of_int (760)) * Rinv) %% q = 230.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_30 ap) 240 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_30 ap) 30 1 _
    (generated_state_progress_30 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_30 ap Hinput)).
qed.

op generated_state_31 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_30 ap) 240 (W16.of_int (760)).

lemma generated_state_progress_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_31 ap) 31.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_30.
  have Hi : 0 <= 30 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 30).
  + rewrite /block /=; exact generated_valid_30.
  have Hcur : generated_block_input (generated_state_30 ap)
      (2 * block * 30) 1.
  + rewrite /block /=; exact (generated_state_input_30 ap Hinput).
  have Hr' : (coeff (W16.of_int (760)) * Rinv) %% q = nth 0 generated_roots 30.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_30 ap) 30 1 (W16.of_int (760))
    Hi Hv Hm (generated_state_progress_30 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_31.

qed.

lemma generated_state_call_30 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_30 ap /\ base = W64.of_int 240 /\ zeta_0 = (W16.of_int (760)) ==>
    res = generated_state_31 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_30.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_30 ap) 240 1
    230 (W16.of_int (760)) generated_valid_30 Hm (generated_state_input_30 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 248 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (248 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (248 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_31 : valid_base 248.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 31; smt().
qed.

lemma generated_twiddle_31 :
  in_qrange (W16.of_int (1212)) /\ (coeff (W16.of_int (1212)) * Rinv) %% q = 3096.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_31 ap) 248 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_31 ap) 31 1 _
    (generated_state_progress_31 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_31 ap Hinput)).
qed.

op generated_state_32 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_31 ap) 248 (W16.of_int (1212)).

lemma generated_state_progress_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_32 ap) 32.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_31.
  have Hi : 0 <= 31 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 31).
  + rewrite /block /=; exact generated_valid_31.
  have Hcur : generated_block_input (generated_state_31 ap)
      (2 * block * 31) 1.
  + rewrite /block /=; exact (generated_state_input_31 ap Hinput).
  have Hr' : (coeff (W16.of_int (1212)) * Rinv) %% q = nth 0 generated_roots 31.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_31 ap) 31 1 (W16.of_int (1212))
    Hi Hv Hm (generated_state_progress_31 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_32.

qed.

lemma generated_state_call_31 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_31 ap /\ base = W64.of_int 248 /\ zeta_0 = (W16.of_int (1212)) ==>
    res = generated_state_32 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_31.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_31 ap) 248 1
    3096 (W16.of_int (1212)) generated_valid_31 Hm (generated_state_input_31 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 256 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (256 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (256 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_32 : valid_base 256.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 32; smt().
qed.

lemma generated_twiddle_32 :
  in_qrange (W16.of_int (-312)) /\ (coeff (W16.of_int (-312)) * Rinv) %% q = 1907.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_32 ap) 256 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_32 ap) 32 1 _
    (generated_state_progress_32 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_32 ap Hinput)).
qed.

op generated_state_33 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_32 ap) 256 (W16.of_int (-312)).

lemma generated_state_progress_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_33 ap) 33.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_32.
  have Hi : 0 <= 32 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 32).
  + rewrite /block /=; exact generated_valid_32.
  have Hcur : generated_block_input (generated_state_32 ap)
      (2 * block * 32) 1.
  + rewrite /block /=; exact (generated_state_input_32 ap Hinput).
  have Hr' : (coeff (W16.of_int (-312)) * Rinv) %% q = nth 0 generated_roots 32.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_32 ap) 32 1 (W16.of_int (-312))
    Hi Hv Hm (generated_state_progress_32 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_33.

qed.

lemma generated_state_call_32 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_32 ap /\ base = W64.of_int 256 /\ zeta_0 = (W16.of_int (-312)) ==>
    res = generated_state_33 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_32.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_32 ap) 256 1
    1907 (W16.of_int (-312)) generated_valid_32 Hm (generated_state_input_32 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 264 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (264 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (264 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_33 : valid_base 264.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 33; smt().
qed.

lemma generated_twiddle_33 :
  in_qrange (W16.of_int (-352)) /\ (coeff (W16.of_int (-352)) * Rinv) %% q = 1531.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_33 ap) 264 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_33 ap) 33 1 _
    (generated_state_progress_33 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_33 ap Hinput)).
qed.

op generated_state_34 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_33 ap) 264 (W16.of_int (-352)).

lemma generated_state_progress_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_34 ap) 34.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_33.
  have Hi : 0 <= 33 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 33).
  + rewrite /block /=; exact generated_valid_33.
  have Hcur : generated_block_input (generated_state_33 ap)
      (2 * block * 33) 1.
  + rewrite /block /=; exact (generated_state_input_33 ap Hinput).
  have Hr' : (coeff (W16.of_int (-352)) * Rinv) %% q = nth 0 generated_roots 33.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_33 ap) 33 1 (W16.of_int (-352))
    Hi Hv Hm (generated_state_progress_33 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_34.

qed.

lemma generated_state_call_33 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_33 ap /\ base = W64.of_int 264 /\ zeta_0 = (W16.of_int (-352)) ==>
    res = generated_state_34 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_33.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_33 ap) 264 1
    1531 (W16.of_int (-352)) generated_valid_33 Hm (generated_state_input_33 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 272 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (272 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (272 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_34 : valid_base 272.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 34; smt().
qed.

lemma generated_twiddle_34 :
  in_qrange (W16.of_int (443)) /\ (coeff (W16.of_int (443)) * Rinv) %% q = 2090.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_34 ap) 272 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_34 ap) 34 1 _
    (generated_state_progress_34 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_34 ap Hinput)).
qed.

op generated_state_35 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_34 ap) 272 (W16.of_int (443)).

lemma generated_state_progress_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_35 ap) 35.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_34.
  have Hi : 0 <= 34 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 34).
  + rewrite /block /=; exact generated_valid_34.
  have Hcur : generated_block_input (generated_state_34 ap)
      (2 * block * 34) 1.
  + rewrite /block /=; exact (generated_state_input_34 ap Hinput).
  have Hr' : (coeff (W16.of_int (443)) * Rinv) %% q = nth 0 generated_roots 34.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_34 ap) 34 1 (W16.of_int (443))
    Hi Hv Hm (generated_state_progress_34 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_35.

qed.

lemma generated_state_call_34 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_34 ap /\ base = W64.of_int 272 /\ zeta_0 = (W16.of_int (443)) ==>
    res = generated_state_35 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_34.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_34 ap) 272 1
    2090 (W16.of_int (443)) generated_valid_34 Hm (generated_state_input_34 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 280 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (280 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (280 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_35 : valid_base 280.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 35; smt().
qed.

lemma generated_twiddle_35 :
  in_qrange (W16.of_int (943)) /\ (coeff (W16.of_int (943)) * Rinv) %% q = 3333.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_35 ap) 280 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_35 ap) 35 1 _
    (generated_state_progress_35 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_35 ap Hinput)).
qed.

op generated_state_36 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_35 ap) 280 (W16.of_int (943)).

lemma generated_state_progress_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_36 ap) 36.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_35.
  have Hi : 0 <= 35 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 35).
  + rewrite /block /=; exact generated_valid_35.
  have Hcur : generated_block_input (generated_state_35 ap)
      (2 * block * 35) 1.
  + rewrite /block /=; exact (generated_state_input_35 ap Hinput).
  have Hr' : (coeff (W16.of_int (943)) * Rinv) %% q = nth 0 generated_roots 35.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_35 ap) 35 1 (W16.of_int (943))
    Hi Hv Hm (generated_state_progress_35 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_36.

qed.

lemma generated_state_call_35 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_35 ap /\ base = W64.of_int 280 /\ zeta_0 = (W16.of_int (943)) ==>
    res = generated_state_36 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_35.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_35 ap) 280 1
    3333 (W16.of_int (943)) generated_valid_35 Hm (generated_state_input_35 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 288 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (288 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (288 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_36 : valid_base 288.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 36; smt().
qed.

lemma generated_twiddle_36 :
  in_qrange (W16.of_int (8)) /\ (coeff (W16.of_int (8)) * Rinv) %% q = 1458.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_36 ap) 288 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_36 ap) 36 1 _
    (generated_state_progress_36 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_36 ap Hinput)).
qed.

op generated_state_37 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_36 ap) 288 (W16.of_int (8)).

lemma generated_state_progress_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_37 ap) 37.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_36.
  have Hi : 0 <= 36 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 36).
  + rewrite /block /=; exact generated_valid_36.
  have Hcur : generated_block_input (generated_state_36 ap)
      (2 * block * 36) 1.
  + rewrite /block /=; exact (generated_state_input_36 ap Hinput).
  have Hr' : (coeff (W16.of_int (8)) * Rinv) %% q = nth 0 generated_roots 36.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_36 ap) 36 1 (W16.of_int (8))
    Hi Hv Hm (generated_state_progress_36 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_37.

qed.

lemma generated_state_call_36 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_36 ap /\ base = W64.of_int 288 /\ zeta_0 = (W16.of_int (8)) ==>
    res = generated_state_37 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_36.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_36 ap) 288 1
    1458 (W16.of_int (8)) generated_valid_36 Hm (generated_state_input_36 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 296 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (296 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (296 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_37 : valid_base 296.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 37; smt().
qed.

lemma generated_twiddle_37 :
  in_qrange (W16.of_int (1250)) /\ (coeff (W16.of_int (1250)) * Rinv) %% q = 1379.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_37 ap) 296 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_37 ap) 37 1 _
    (generated_state_progress_37 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_37 ap Hinput)).
qed.

op generated_state_38 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_37 ap) 296 (W16.of_int (1250)).

lemma generated_state_progress_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_38 ap) 38.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_37.
  have Hi : 0 <= 37 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 37).
  + rewrite /block /=; exact generated_valid_37.
  have Hcur : generated_block_input (generated_state_37 ap)
      (2 * block * 37) 1.
  + rewrite /block /=; exact (generated_state_input_37 ap Hinput).
  have Hr' : (coeff (W16.of_int (1250)) * Rinv) %% q = nth 0 generated_roots 37.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_37 ap) 37 1 (W16.of_int (1250))
    Hi Hv Hm (generated_state_progress_37 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_38.

qed.

lemma generated_state_call_37 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_37 ap /\ base = W64.of_int 296 /\ zeta_0 = (W16.of_int (1250)) ==>
    res = generated_state_38 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_37.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_37 ap) 296 1
    1379 (W16.of_int (1250)) generated_valid_37 Hm (generated_state_input_37 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 304 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (304 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (304 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_38 : valid_base 304.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 38; smt().
qed.

lemma generated_twiddle_38 :
  in_qrange (W16.of_int (-100)) /\ (coeff (W16.of_int (-100)) * Rinv) %% q = 2517.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_38 ap) 304 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_38 ap) 38 1 _
    (generated_state_progress_38 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_38 ap Hinput)).
qed.

op generated_state_39 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_38 ap) 304 (W16.of_int (-100)).

lemma generated_state_progress_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_39 ap) 39.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_38.
  have Hi : 0 <= 38 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 38).
  + rewrite /block /=; exact generated_valid_38.
  have Hcur : generated_block_input (generated_state_38 ap)
      (2 * block * 38) 1.
  + rewrite /block /=; exact (generated_state_input_38 ap Hinput).
  have Hr' : (coeff (W16.of_int (-100)) * Rinv) %% q = nth 0 generated_roots 38.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_38 ap) 38 1 (W16.of_int (-100))
    Hi Hv Hm (generated_state_progress_38 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_39.

qed.

lemma generated_state_call_38 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_38 ap /\ base = W64.of_int 304 /\ zeta_0 = (W16.of_int (-100)) ==>
    res = generated_state_39 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_38.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_38 ap) 304 1
    2517 (W16.of_int (-100)) generated_valid_38 Hm (generated_state_input_38 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 312 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (312 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (312 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_39 : valid_base 312.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 39; smt().
qed.

lemma generated_twiddle_39 :
  in_qrange (W16.of_int (1660)) /\ (coeff (W16.of_int (1660)) * Rinv) %% q = 1776.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_39 ap) 312 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_39 ap) 39 1 _
    (generated_state_progress_39 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_39 ap Hinput)).
qed.

op generated_state_40 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_39 ap) 312 (W16.of_int (1660)).

lemma generated_state_progress_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_40 ap) 40.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_39.
  have Hi : 0 <= 39 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 39).
  + rewrite /block /=; exact generated_valid_39.
  have Hcur : generated_block_input (generated_state_39 ap)
      (2 * block * 39) 1.
  + rewrite /block /=; exact (generated_state_input_39 ap Hinput).
  have Hr' : (coeff (W16.of_int (1660)) * Rinv) %% q = nth 0 generated_roots 39.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_39 ap) 39 1 (W16.of_int (1660))
    Hi Hv Hm (generated_state_progress_39 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_40.

qed.

lemma generated_state_call_39 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_39 ap /\ base = W64.of_int 312 /\ zeta_0 = (W16.of_int (1660)) ==>
    res = generated_state_40 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_39.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_39 ap) 312 1
    1776 (W16.of_int (1660)) generated_valid_39 Hm (generated_state_input_39 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 320 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (320 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (320 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_40 : valid_base 320.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 40; smt().
qed.

lemma generated_twiddle_40 :
  in_qrange (W16.of_int (-31)) /\ (coeff (W16.of_int (-31)) * Rinv) %% q = 400.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_40 ap) 320 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_40 ap) 40 1 _
    (generated_state_progress_40 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_40 ap Hinput)).
qed.

op generated_state_41 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_40 ap) 320 (W16.of_int (-31)).

lemma generated_state_progress_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_41 ap) 41.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_40.
  have Hi : 0 <= 40 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 40).
  + rewrite /block /=; exact generated_valid_40.
  have Hcur : generated_block_input (generated_state_40 ap)
      (2 * block * 40) 1.
  + rewrite /block /=; exact (generated_state_input_40 ap Hinput).
  have Hr' : (coeff (W16.of_int (-31)) * Rinv) %% q = nth 0 generated_roots 40.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_40 ap) 40 1 (W16.of_int (-31))
    Hi Hv Hm (generated_state_progress_40 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_41.

qed.

lemma generated_state_call_40 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_40 ap /\ base = W64.of_int 320 /\ zeta_0 = (W16.of_int (-31)) ==>
    res = generated_state_41 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_40.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_40 ap) 320 1
    400 (W16.of_int (-31)) generated_valid_40 Hm (generated_state_input_40 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 328 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (328 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (328 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_41 : valid_base 328.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 41; smt().
qed.

lemma generated_twiddle_41 :
  in_qrange (W16.of_int (1206)) /\ (coeff (W16.of_int (1206)) * Rinv) %% q = 274.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_41 ap) 328 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_41 ap) 41 1 _
    (generated_state_progress_41 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_41 ap Hinput)).
qed.

op generated_state_42 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_41 ap) 328 (W16.of_int (1206)).

lemma generated_state_progress_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_42 ap) 42.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_41.
  have Hi : 0 <= 41 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 41).
  + rewrite /block /=; exact generated_valid_41.
  have Hcur : generated_block_input (generated_state_41 ap)
      (2 * block * 41) 1.
  + rewrite /block /=; exact (generated_state_input_41 ap Hinput).
  have Hr' : (coeff (W16.of_int (1206)) * Rinv) %% q = nth 0 generated_roots 41.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_41 ap) 41 1 (W16.of_int (1206))
    Hi Hv Hm (generated_state_progress_41 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_42.

qed.

lemma generated_state_call_41 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_41 ap /\ base = W64.of_int 328 /\ zeta_0 = (W16.of_int (1206)) ==>
    res = generated_state_42 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_41.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_41 ap) 328 1
    274 (W16.of_int (1206)) generated_valid_41 Hm (generated_state_input_41 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 336 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (336 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (336 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_42 : valid_base 336.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 42; smt().
qed.

lemma generated_twiddle_42 :
  in_qrange (W16.of_int (-1341)) /\ (coeff (W16.of_int (-1341)) * Rinv) %% q = 1914.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_42 ap) 336 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_42 ap) 42 1 _
    (generated_state_progress_42 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_42 ap Hinput)).
qed.

op generated_state_43 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_42 ap) 336 (W16.of_int (-1341)).

lemma generated_state_progress_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_43 ap) 43.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_42.
  have Hi : 0 <= 42 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 42).
  + rewrite /block /=; exact generated_valid_42.
  have Hcur : generated_block_input (generated_state_42 ap)
      (2 * block * 42) 1.
  + rewrite /block /=; exact (generated_state_input_42 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1341)) * Rinv) %% q = nth 0 generated_roots 42.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_42 ap) 42 1 (W16.of_int (-1341))
    Hi Hv Hm (generated_state_progress_42 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_43.

qed.

lemma generated_state_call_42 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_42 ap /\ base = W64.of_int 336 /\ zeta_0 = (W16.of_int (-1341)) ==>
    res = generated_state_43 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_42.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_42 ap) 336 1
    1914 (W16.of_int (-1341)) generated_valid_42 Hm (generated_state_input_42 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 344 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (344 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (344 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_43 : valid_base 344.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 43; smt().
qed.

lemma generated_twiddle_43 :
  in_qrange (W16.of_int (-1247)) /\ (coeff (W16.of_int (-1247)) * Rinv) %% q = 32.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_43 ap) 344 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_43 ap) 43 1 _
    (generated_state_progress_43 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_43 ap Hinput)).
qed.

op generated_state_44 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_43 ap) 344 (W16.of_int (-1247)).

lemma generated_state_progress_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_44 ap) 44.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_43.
  have Hi : 0 <= 43 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 43).
  + rewrite /block /=; exact generated_valid_43.
  have Hcur : generated_block_input (generated_state_43 ap)
      (2 * block * 43) 1.
  + rewrite /block /=; exact (generated_state_input_43 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1247)) * Rinv) %% q = nth 0 generated_roots 43.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_43 ap) 43 1 (W16.of_int (-1247))
    Hi Hv Hm (generated_state_progress_43 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_44.

qed.

lemma generated_state_call_43 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_43 ap /\ base = W64.of_int 344 /\ zeta_0 = (W16.of_int (-1247)) ==>
    res = generated_state_44 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_43.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_43 ap) 344 1
    32 (W16.of_int (-1247)) generated_valid_43 Hm (generated_state_input_43 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 352 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (352 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (352 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_44 : valid_base 352.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 44; smt().
qed.

lemma generated_twiddle_44 :
  in_qrange (W16.of_int (444)) /\ (coeff (W16.of_int (444)) * Rinv) %% q = 1408.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_44 ap) 352 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_44 ap) 44 1 _
    (generated_state_progress_44 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_44 ap Hinput)).
qed.

op generated_state_45 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_44 ap) 352 (W16.of_int (444)).

lemma generated_state_progress_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_45 ap) 45.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_44.
  have Hi : 0 <= 44 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 44).
  + rewrite /block /=; exact generated_valid_44.
  have Hcur : generated_block_input (generated_state_44 ap)
      (2 * block * 44) 1.
  + rewrite /block /=; exact (generated_state_input_44 ap Hinput).
  have Hr' : (coeff (W16.of_int (444)) * Rinv) %% q = nth 0 generated_roots 44.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_44 ap) 44 1 (W16.of_int (444))
    Hi Hv Hm (generated_state_progress_44 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_45.

qed.

lemma generated_state_call_44 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_44 ap /\ base = W64.of_int 352 /\ zeta_0 = (W16.of_int (444)) ==>
    res = generated_state_45 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_44.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_44 ap) 352 1
    1408 (W16.of_int (444)) generated_valid_44 Hm (generated_state_input_44 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 360 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (360 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (360 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_45 : valid_base 360.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 45; smt().
qed.

lemma generated_twiddle_45 :
  in_qrange (W16.of_int (235)) /\ (coeff (W16.of_int (235)) * Rinv) %% q = 2209.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_45 ap) 360 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_45 ap) 45 1 _
    (generated_state_progress_45 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_45 ap Hinput)).
qed.

op generated_state_46 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_45 ap) 360 (W16.of_int (235)).

lemma generated_state_progress_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_46 ap) 46.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_45.
  have Hi : 0 <= 45 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 45).
  + rewrite /block /=; exact generated_valid_45.
  have Hcur : generated_block_input (generated_state_45 ap)
      (2 * block * 45) 1.
  + rewrite /block /=; exact (generated_state_input_45 ap Hinput).
  have Hr' : (coeff (W16.of_int (235)) * Rinv) %% q = nth 0 generated_roots 45.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_45 ap) 45 1 (W16.of_int (235))
    Hi Hv Hm (generated_state_progress_45 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_46.

qed.

lemma generated_state_call_45 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_45 ap /\ base = W64.of_int 360 /\ zeta_0 = (W16.of_int (235)) ==>
    res = generated_state_46 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_45.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_45 ap) 360 1
    2209 (W16.of_int (235)) generated_valid_45 Hm (generated_state_input_45 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 368 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (368 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (368 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_46 : valid_base 368.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 46; smt().
qed.

lemma generated_twiddle_46 :
  in_qrange (W16.of_int (1364)) /\ (coeff (W16.of_int (1364)) * Rinv) %% q = 3142.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_46 ap) 368 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_46 ap) 46 1 _
    (generated_state_progress_46 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_46 ap Hinput)).
qed.

op generated_state_47 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_46 ap) 368 (W16.of_int (1364)).

lemma generated_state_progress_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_47 ap) 47.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_46.
  have Hi : 0 <= 46 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 46).
  + rewrite /block /=; exact generated_valid_46.
  have Hcur : generated_block_input (generated_state_46 ap)
      (2 * block * 46) 1.
  + rewrite /block /=; exact (generated_state_input_46 ap Hinput).
  have Hr' : (coeff (W16.of_int (1364)) * Rinv) %% q = nth 0 generated_roots 46.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_46 ap) 46 1 (W16.of_int (1364))
    Hi Hv Hm (generated_state_progress_46 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_47.

qed.

lemma generated_state_call_46 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_46 ap /\ base = W64.of_int 368 /\ zeta_0 = (W16.of_int (1364)) ==>
    res = generated_state_47 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_46.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_46 ap) 368 1
    3142 (W16.of_int (1364)) generated_valid_46 Hm (generated_state_input_46 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 376 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (376 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (376 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_47 : valid_base 376.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 47; smt().
qed.

lemma generated_twiddle_47 :
  in_qrange (W16.of_int (-1209)) /\ (coeff (W16.of_int (-1209)) * Rinv) %% q = 1772.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_47 ap) 376 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_47 ap) 47 1 _
    (generated_state_progress_47 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_47 ap Hinput)).
qed.

op generated_state_48 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_47 ap) 376 (W16.of_int (-1209)).

lemma generated_state_progress_48 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_48 ap) 48.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_47.
  have Hi : 0 <= 47 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 47).
  + rewrite /block /=; exact generated_valid_47.
  have Hcur : generated_block_input (generated_state_47 ap)
      (2 * block * 47) 1.
  + rewrite /block /=; exact (generated_state_input_47 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1209)) * Rinv) %% q = nth 0 generated_roots 47.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_47 ap) 47 1 (W16.of_int (-1209))
    Hi Hv Hm (generated_state_progress_47 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_48.

qed.

lemma generated_state_call_47 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_47 ap /\ base = W64.of_int 376 /\ zeta_0 = (W16.of_int (-1209)) ==>
    res = generated_state_48 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_47.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_47 ap) 376 1
    1772 (W16.of_int (-1209)) generated_valid_47 Hm (generated_state_input_47 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_48 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 384 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (384 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (384 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_48 : valid_base 384.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 48; smt().
qed.

lemma generated_twiddle_48 :
  in_qrange (W16.of_int (361)) /\ (coeff (W16.of_int (361)) * Rinv) %% q = 2702.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_48 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_48 ap) 384 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_48 ap) 48 1 _
    (generated_state_progress_48 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_48 ap Hinput)).
qed.

op generated_state_49 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_48 ap) 384 (W16.of_int (361)).

lemma generated_state_progress_49 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_49 ap) 49.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_48.
  have Hi : 0 <= 48 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 48).
  + rewrite /block /=; exact generated_valid_48.
  have Hcur : generated_block_input (generated_state_48 ap)
      (2 * block * 48) 1.
  + rewrite /block /=; exact (generated_state_input_48 ap Hinput).
  have Hr' : (coeff (W16.of_int (361)) * Rinv) %% q = nth 0 generated_roots 48.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_48 ap) 48 1 (W16.of_int (361))
    Hi Hv Hm (generated_state_progress_48 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_49.

qed.

lemma generated_state_call_48 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_48 ap /\ base = W64.of_int 384 /\ zeta_0 = (W16.of_int (361)) ==>
    res = generated_state_49 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_48.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_48 ap) 384 1
    2702 (W16.of_int (361)) generated_valid_48 Hm (generated_state_input_48 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_49 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 392 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (392 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (392 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_49 : valid_base 392.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 49; smt().
qed.

lemma generated_twiddle_49 :
  in_qrange (W16.of_int (230)) /\ (coeff (W16.of_int (230)) * Rinv) %% q = 2162.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_49 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_49 ap) 392 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_49 ap) 49 1 _
    (generated_state_progress_49 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_49 ap Hinput)).
qed.

op generated_state_50 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_49 ap) 392 (W16.of_int (230)).

lemma generated_state_progress_50 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_50 ap) 50.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_49.
  have Hi : 0 <= 49 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 49).
  + rewrite /block /=; exact generated_valid_49.
  have Hcur : generated_block_input (generated_state_49 ap)
      (2 * block * 49) 1.
  + rewrite /block /=; exact (generated_state_input_49 ap Hinput).
  have Hr' : (coeff (W16.of_int (230)) * Rinv) %% q = nth 0 generated_roots 49.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_49 ap) 49 1 (W16.of_int (230))
    Hi Hv Hm (generated_state_progress_49 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_50.

qed.

lemma generated_state_call_49 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_49 ap /\ base = W64.of_int 392 /\ zeta_0 = (W16.of_int (230)) ==>
    res = generated_state_50 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_49.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_49 ap) 392 1
    2162 (W16.of_int (230)) generated_valid_49 Hm (generated_state_input_49 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_50 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 400 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (400 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (400 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_50 : valid_base 400.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 50; smt().
qed.

lemma generated_twiddle_50 :
  in_qrange (W16.of_int (673)) /\ (coeff (W16.of_int (673)) * Rinv) %% q = 795.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_50 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_50 ap) 400 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_50 ap) 50 1 _
    (generated_state_progress_50 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_50 ap Hinput)).
qed.

op generated_state_51 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_50 ap) 400 (W16.of_int (673)).

lemma generated_state_progress_51 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_51 ap) 51.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_50.
  have Hi : 0 <= 50 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 50).
  + rewrite /block /=; exact generated_valid_50.
  have Hcur : generated_block_input (generated_state_50 ap)
      (2 * block * 50) 1.
  + rewrite /block /=; exact (generated_state_input_50 ap Hinput).
  have Hr' : (coeff (W16.of_int (673)) * Rinv) %% q = nth 0 generated_roots 50.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_50 ap) 50 1 (W16.of_int (673))
    Hi Hv Hm (generated_state_progress_50 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_51.

qed.

lemma generated_state_call_50 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_50 ap /\ base = W64.of_int 400 /\ zeta_0 = (W16.of_int (673)) ==>
    res = generated_state_51 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_50.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_50 ap) 400 1
    795 (W16.of_int (673)) generated_valid_50 Hm (generated_state_input_50 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_51 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 408 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (408 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (408 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_51 : valid_base 408.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 51; smt().
qed.

lemma generated_twiddle_51 :
  in_qrange (W16.of_int (582)) /\ (coeff (W16.of_int (582)) * Rinv) %% q = 631.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_51 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_51 ap) 408 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_51 ap) 51 1 _
    (generated_state_progress_51 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_51 ap Hinput)).
qed.

op generated_state_52 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_51 ap) 408 (W16.of_int (582)).

lemma generated_state_progress_52 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_52 ap) 52.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_51.
  have Hi : 0 <= 51 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 51).
  + rewrite /block /=; exact generated_valid_51.
  have Hcur : generated_block_input (generated_state_51 ap)
      (2 * block * 51) 1.
  + rewrite /block /=; exact (generated_state_input_51 ap Hinput).
  have Hr' : (coeff (W16.of_int (582)) * Rinv) %% q = nth 0 generated_roots 51.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_51 ap) 51 1 (W16.of_int (582))
    Hi Hv Hm (generated_state_progress_51 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_52.

qed.

lemma generated_state_call_51 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_51 ap /\ base = W64.of_int 408 /\ zeta_0 = (W16.of_int (582)) ==>
    res = generated_state_52 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_51.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_51 ap) 408 1
    631 (W16.of_int (582)) generated_valid_51 Hm (generated_state_input_51 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_52 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 416 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (416 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (416 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_52 : valid_base 416.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 52; smt().
qed.

lemma generated_twiddle_52 :
  in_qrange (W16.of_int (1409)) /\ (coeff (W16.of_int (1409)) * Rinv) %% q = 108.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_52 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_52 ap) 416 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_52 ap) 52 1 _
    (generated_state_progress_52 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_52 ap Hinput)).
qed.

op generated_state_53 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_52 ap) 416 (W16.of_int (1409)).

lemma generated_state_progress_53 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_53 ap) 53.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_52.
  have Hi : 0 <= 52 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 52).
  + rewrite /block /=; exact generated_valid_52.
  have Hcur : generated_block_input (generated_state_52 ap)
      (2 * block * 52) 1.
  + rewrite /block /=; exact (generated_state_input_52 ap Hinput).
  have Hr' : (coeff (W16.of_int (1409)) * Rinv) %% q = nth 0 generated_roots 52.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_52 ap) 52 1 (W16.of_int (1409))
    Hi Hv Hm (generated_state_progress_52 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_53.

qed.

lemma generated_state_call_52 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_52 ap /\ base = W64.of_int 416 /\ zeta_0 = (W16.of_int (1409)) ==>
    res = generated_state_53 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_52.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_52 ap) 416 1
    108 (W16.of_int (1409)) generated_valid_52 Hm (generated_state_input_52 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_53 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 424 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (424 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (424 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_53 : valid_base 424.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 53; smt().
qed.

lemma generated_twiddle_53 :
  in_qrange (W16.of_int (1501)) /\ (coeff (W16.of_int (1501)) * Rinv) %% q = 3047.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_53 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_53 ap) 424 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_53 ap) 53 1 _
    (generated_state_progress_53 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_53 ap Hinput)).
qed.

op generated_state_54 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_53 ap) 424 (W16.of_int (1501)).

lemma generated_state_progress_54 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_54 ap) 54.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_53.
  have Hi : 0 <= 53 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 53).
  + rewrite /block /=; exact generated_valid_53.
  have Hcur : generated_block_input (generated_state_53 ap)
      (2 * block * 53) 1.
  + rewrite /block /=; exact (generated_state_input_53 ap Hinput).
  have Hr' : (coeff (W16.of_int (1501)) * Rinv) %% q = nth 0 generated_roots 53.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_53 ap) 53 1 (W16.of_int (1501))
    Hi Hv Hm (generated_state_progress_53 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_54.

qed.

lemma generated_state_call_53 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_53 ap /\ base = W64.of_int 424 /\ zeta_0 = (W16.of_int (1501)) ==>
    res = generated_state_54 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_53.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_53 ap) 424 1
    3047 (W16.of_int (1501)) generated_valid_53 Hm (generated_state_input_53 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_54 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 432 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (432 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (432 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_54 : valid_base 432.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 54; smt().
qed.

lemma generated_twiddle_54 :
  in_qrange (W16.of_int (1401)) /\ (coeff (W16.of_int (1401)) * Rinv) %% q = 2107.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_54 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_54 ap) 432 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_54 ap) 54 1 _
    (generated_state_progress_54 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_54 ap Hinput)).
qed.

op generated_state_55 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_54 ap) 432 (W16.of_int (1401)).

lemma generated_state_progress_55 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_55 ap) 55.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_54.
  have Hi : 0 <= 54 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 54).
  + rewrite /block /=; exact generated_valid_54.
  have Hcur : generated_block_input (generated_state_54 ap)
      (2 * block * 54) 1.
  + rewrite /block /=; exact (generated_state_input_54 ap Hinput).
  have Hr' : (coeff (W16.of_int (1401)) * Rinv) %% q = nth 0 generated_roots 54.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_54 ap) 54 1 (W16.of_int (1401))
    Hi Hv Hm (generated_state_progress_54 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_55.

qed.

lemma generated_state_call_54 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_54 ap /\ base = W64.of_int 432 /\ zeta_0 = (W16.of_int (1401)) ==>
    res = generated_state_55 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_54.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_54 ap) 432 1
    2107 (W16.of_int (1401)) generated_valid_54 Hm (generated_state_input_54 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_55 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 440 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (440 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (440 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_55 : valid_base 440.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 55; smt().
qed.

lemma generated_twiddle_55 :
  in_qrange (W16.of_int (251)) /\ (coeff (W16.of_int (251)) * Rinv) %% q = 1668.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_55 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_55 ap) 440 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_55 ap) 55 1 _
    (generated_state_progress_55 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_55 ap Hinput)).
qed.

op generated_state_56 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_55 ap) 440 (W16.of_int (251)).

lemma generated_state_progress_56 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_56 ap) 56.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_55.
  have Hi : 0 <= 55 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 55).
  + rewrite /block /=; exact generated_valid_55.
  have Hcur : generated_block_input (generated_state_55 ap)
      (2 * block * 55) 1.
  + rewrite /block /=; exact (generated_state_input_55 ap Hinput).
  have Hr' : (coeff (W16.of_int (251)) * Rinv) %% q = nth 0 generated_roots 55.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_55 ap) 55 1 (W16.of_int (251))
    Hi Hv Hm (generated_state_progress_55 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_56.

qed.

lemma generated_state_call_55 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_55 ap /\ base = W64.of_int 440 /\ zeta_0 = (W16.of_int (251)) ==>
    res = generated_state_56 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_55.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_55 ap) 440 1
    1668 (W16.of_int (251)) generated_valid_55 Hm (generated_state_input_55 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_56 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 448 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (448 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (448 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_56 : valid_base 448.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 56; smt().
qed.

lemma generated_twiddle_56 :
  in_qrange (W16.of_int (1022)) /\ (coeff (W16.of_int (1022)) * Rinv) %% q = 1310.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_56 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_56 ap) 448 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_56 ap) 56 1 _
    (generated_state_progress_56 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_56 ap Hinput)).
qed.

op generated_state_57 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_56 ap) 448 (W16.of_int (1022)).

lemma generated_state_progress_57 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_57 ap) 57.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_56.
  have Hi : 0 <= 56 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 56).
  + rewrite /block /=; exact generated_valid_56.
  have Hcur : generated_block_input (generated_state_56 ap)
      (2 * block * 56) 1.
  + rewrite /block /=; exact (generated_state_input_56 ap Hinput).
  have Hr' : (coeff (W16.of_int (1022)) * Rinv) %% q = nth 0 generated_roots 56.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_56 ap) 56 1 (W16.of_int (1022))
    Hi Hv Hm (generated_state_progress_56 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_57.

qed.

lemma generated_state_call_56 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_56 ap /\ base = W64.of_int 448 /\ zeta_0 = (W16.of_int (1022)) ==>
    res = generated_state_57 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_56.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_56 ap) 448 1
    1310 (W16.of_int (1022)) generated_valid_56 Hm (generated_state_input_56 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_57 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 456 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (456 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (456 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_57 : valid_base 456.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 57; smt().
qed.

lemma generated_twiddle_57 :
  in_qrange (W16.of_int (-1063)) /\ (coeff (W16.of_int (-1063)) * Rinv) %% q = 2453.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_57 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_57 ap) 456 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_57 ap) 57 1 _
    (generated_state_progress_57 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_57 ap Hinput)).
qed.

op generated_state_58 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_57 ap) 456 (W16.of_int (-1063)).

lemma generated_state_progress_58 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_58 ap) 58.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_57.
  have Hi : 0 <= 57 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 57).
  + rewrite /block /=; exact generated_valid_57.
  have Hcur : generated_block_input (generated_state_57 ap)
      (2 * block * 57) 1.
  + rewrite /block /=; exact (generated_state_input_57 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1063)) * Rinv) %% q = nth 0 generated_roots 57.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_57 ap) 57 1 (W16.of_int (-1063))
    Hi Hv Hm (generated_state_progress_57 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_58.

qed.

lemma generated_state_call_57 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_57 ap /\ base = W64.of_int 456 /\ zeta_0 = (W16.of_int (-1063)) ==>
    res = generated_state_58 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_57.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_57 ap) 456 1
    2453 (W16.of_int (-1063)) generated_valid_57 Hm (generated_state_input_57 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_58 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 464 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (464 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (464 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_58 : valid_base 464.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 58; smt().
qed.

lemma generated_twiddle_58 :
  in_qrange (W16.of_int (1053)) /\ (coeff (W16.of_int (1053)) * Rinv) %% q = 910.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_58 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_58 ap) 464 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_58 ap) 58 1 _
    (generated_state_progress_58 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_58 ap Hinput)).
qed.

op generated_state_59 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_58 ap) 464 (W16.of_int (1053)).

lemma generated_state_progress_59 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_59 ap) 59.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_58.
  have Hi : 0 <= 58 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 58).
  + rewrite /block /=; exact generated_valid_58.
  have Hcur : generated_block_input (generated_state_58 ap)
      (2 * block * 58) 1.
  + rewrite /block /=; exact (generated_state_input_58 ap Hinput).
  have Hr' : (coeff (W16.of_int (1053)) * Rinv) %% q = nth 0 generated_roots 58.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_58 ap) 58 1 (W16.of_int (1053))
    Hi Hv Hm (generated_state_progress_58 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_59.

qed.

lemma generated_state_call_58 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_58 ap /\ base = W64.of_int 464 /\ zeta_0 = (W16.of_int (1053)) ==>
    res = generated_state_59 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_58.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_58 ap) 464 1
    910 (W16.of_int (1053)) generated_valid_58 Hm (generated_state_input_58 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_59 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 472 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (472 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (472 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_59 : valid_base 472.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 59; smt().
qed.

lemma generated_twiddle_59 :
  in_qrange (W16.of_int (1188)) /\ (coeff (W16.of_int (1188)) * Rinv) %% q = 2179.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_59 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_59 ap) 472 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_59 ap) 59 1 _
    (generated_state_progress_59 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_59 ap Hinput)).
qed.

op generated_state_60 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_59 ap) 472 (W16.of_int (1188)).

lemma generated_state_progress_60 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_60 ap) 60.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_59.
  have Hi : 0 <= 59 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 59).
  + rewrite /block /=; exact generated_valid_59.
  have Hcur : generated_block_input (generated_state_59 ap)
      (2 * block * 59) 1.
  + rewrite /block /=; exact (generated_state_input_59 ap Hinput).
  have Hr' : (coeff (W16.of_int (1188)) * Rinv) %% q = nth 0 generated_roots 59.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_59 ap) 59 1 (W16.of_int (1188))
    Hi Hv Hm (generated_state_progress_59 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_60.

qed.

lemma generated_state_call_59 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_59 ap /\ base = W64.of_int 472 /\ zeta_0 = (W16.of_int (1188)) ==>
    res = generated_state_60 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_59.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_59 ap) 472 1
    2179 (W16.of_int (1188)) generated_valid_59 Hm (generated_state_input_59 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_60 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 480 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (480 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (480 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_60 : valid_base 480.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 60; smt().
qed.

lemma generated_twiddle_60 :
  in_qrange (W16.of_int (417)) /\ (coeff (W16.of_int (417)) * Rinv) %% q = 2537.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_60 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_60 ap) 480 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_60 ap) 60 1 _
    (generated_state_progress_60 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_60 ap Hinput)).
qed.

op generated_state_61 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_60 ap) 480 (W16.of_int (417)).

lemma generated_state_progress_61 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_61 ap) 61.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_60.
  have Hi : 0 <= 60 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 60).
  + rewrite /block /=; exact generated_valid_60.
  have Hcur : generated_block_input (generated_state_60 ap)
      (2 * block * 60) 1.
  + rewrite /block /=; exact (generated_state_input_60 ap Hinput).
  have Hr' : (coeff (W16.of_int (417)) * Rinv) %% q = nth 0 generated_roots 60.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_60 ap) 60 1 (W16.of_int (417))
    Hi Hv Hm (generated_state_progress_60 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_61.

qed.

lemma generated_state_call_60 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_60 ap /\ base = W64.of_int 480 /\ zeta_0 = (W16.of_int (417)) ==>
    res = generated_state_61 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_60.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_60 ap) 480 1
    2537 (W16.of_int (417)) generated_valid_60 Hm (generated_state_input_60 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_61 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 488 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (488 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (488 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_61 : valid_base 488.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 61; smt().
qed.

lemma generated_twiddle_61 :
  in_qrange (W16.of_int (-1391)) /\ (coeff (W16.of_int (-1391)) * Rinv) %% q = 1444.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_61 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_61 ap) 488 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_61 ap) 61 1 _
    (generated_state_progress_61 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_61 ap Hinput)).
qed.

op generated_state_62 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_61 ap) 488 (W16.of_int (-1391)).

lemma generated_state_progress_62 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_62 ap) 62.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_61.
  have Hi : 0 <= 61 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 61).
  + rewrite /block /=; exact generated_valid_61.
  have Hcur : generated_block_input (generated_state_61 ap)
      (2 * block * 61) 1.
  + rewrite /block /=; exact (generated_state_input_61 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1391)) * Rinv) %% q = nth 0 generated_roots 61.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_61 ap) 61 1 (W16.of_int (-1391))
    Hi Hv Hm (generated_state_progress_61 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_62.

qed.

lemma generated_state_call_61 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_61 ap /\ base = W64.of_int 488 /\ zeta_0 = (W16.of_int (-1391)) ==>
    res = generated_state_62 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_61.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_61 ap) 488 1
    1444 (W16.of_int (-1391)) generated_valid_61 Hm (generated_state_input_61 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_62 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 496 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (496 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (496 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_62 : valid_base 496.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 62; smt().
qed.

lemma generated_twiddle_62 :
  in_qrange (W16.of_int (-27)) /\ (coeff (W16.of_int (-27)) * Rinv) %% q = 1129.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_62 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_62 ap) 496 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_62 ap) 62 1 _
    (generated_state_progress_62 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_62 ap Hinput)).
qed.

op generated_state_63 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_62 ap) 496 (W16.of_int (-27)).

lemma generated_state_progress_63 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_63 ap) 63.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_62.
  have Hi : 0 <= 62 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 62).
  + rewrite /block /=; exact generated_valid_62.
  have Hcur : generated_block_input (generated_state_62 ap)
      (2 * block * 62) 1.
  + rewrite /block /=; exact (generated_state_input_62 ap Hinput).
  have Hr' : (coeff (W16.of_int (-27)) * Rinv) %% q = nth 0 generated_roots 62.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_62 ap) 62 1 (W16.of_int (-27))
    Hi Hv Hm (generated_state_progress_62 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_63.

qed.

lemma generated_state_call_62 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_62 ap /\ base = W64.of_int 496 /\ zeta_0 = (W16.of_int (-27)) ==>
    res = generated_state_63 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_62.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_62 ap) 496 1
    1129 (W16.of_int (-27)) generated_valid_62 Hm (generated_state_input_62 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_63 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 504 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (504 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (504 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_63 : valid_base 504.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 63; smt().
qed.

lemma generated_twiddle_63 :
  in_qrange (W16.of_int (-1626)) /\ (coeff (W16.of_int (-1626)) * Rinv) %% q = 2692.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_63 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_63 ap) 504 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_63 ap) 63 1 _
    (generated_state_progress_63 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_63 ap Hinput)).
qed.

op generated_state_64 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_63 ap) 504 (W16.of_int (-1626)).

lemma generated_state_progress_64 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_64 ap) 64.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_63.
  have Hi : 0 <= 63 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 63).
  + rewrite /block /=; exact generated_valid_63.
  have Hcur : generated_block_input (generated_state_63 ap)
      (2 * block * 63) 1.
  + rewrite /block /=; exact (generated_state_input_63 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1626)) * Rinv) %% q = nth 0 generated_roots 63.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_63 ap) 63 1 (W16.of_int (-1626))
    Hi Hv Hm (generated_state_progress_63 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_64.

qed.

lemma generated_state_call_63 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_63 ap /\ base = W64.of_int 504 /\ zeta_0 = (W16.of_int (-1626)) ==>
    res = generated_state_64 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_63.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_63 ap) 504 1
    2692 (W16.of_int (-1626)) generated_valid_63 Hm (generated_state_input_63 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_64 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 512 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (512 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (512 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_64 : valid_base 512.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 64; smt().
qed.

lemma generated_twiddle_64 :
  in_qrange (W16.of_int (1685)) /\ (coeff (W16.of_int (1685)) * Rinv) %% q = 2011.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_64 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_64 ap) 512 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_64 ap) 64 1 _
    (generated_state_progress_64 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_64 ap Hinput)).
qed.

op generated_state_65 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_64 ap) 512 (W16.of_int (1685)).

lemma generated_state_progress_65 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_65 ap) 65.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_64.
  have Hi : 0 <= 64 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 64).
  + rewrite /block /=; exact generated_valid_64.
  have Hcur : generated_block_input (generated_state_64 ap)
      (2 * block * 64) 1.
  + rewrite /block /=; exact (generated_state_input_64 ap Hinput).
  have Hr' : (coeff (W16.of_int (1685)) * Rinv) %% q = nth 0 generated_roots 64.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_64 ap) 64 1 (W16.of_int (1685))
    Hi Hv Hm (generated_state_progress_64 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_65.

qed.

lemma generated_state_call_64 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_64 ap /\ base = W64.of_int 512 /\ zeta_0 = (W16.of_int (1685)) ==>
    res = generated_state_65 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_64.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_64 ap) 512 1
    2011 (W16.of_int (1685)) generated_valid_64 Hm (generated_state_input_64 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_65 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 520 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (520 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (520 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_65 : valid_base 520.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 65; smt().
qed.

lemma generated_twiddle_65 :
  in_qrange (W16.of_int (-315)) /\ (coeff (W16.of_int (-315)) * Rinv) %% q = 496.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_65 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_65 ap) 520 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_65 ap) 65 1 _
    (generated_state_progress_65 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_65 ap Hinput)).
qed.

op generated_state_66 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_65 ap) 520 (W16.of_int (-315)).

lemma generated_state_progress_66 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_66 ap) 66.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_65.
  have Hi : 0 <= 65 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 65).
  + rewrite /block /=; exact generated_valid_65.
  have Hcur : generated_block_input (generated_state_65 ap)
      (2 * block * 65) 1.
  + rewrite /block /=; exact (generated_state_input_65 ap Hinput).
  have Hr' : (coeff (W16.of_int (-315)) * Rinv) %% q = nth 0 generated_roots 65.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_65 ap) 65 1 (W16.of_int (-315))
    Hi Hv Hm (generated_state_progress_65 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_66.

qed.

lemma generated_state_call_65 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_65 ap /\ base = W64.of_int 520 /\ zeta_0 = (W16.of_int (-315)) ==>
    res = generated_state_66 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_65.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_65 ap) 520 1
    496 (W16.of_int (-315)) generated_valid_65 Hm (generated_state_input_65 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_66 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 528 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (528 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (528 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_66 : valid_base 528.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 66; smt().
qed.

lemma generated_twiddle_66 :
  in_qrange (W16.of_int (1408)) /\ (coeff (W16.of_int (1408)) * Rinv) %% q = 790.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_66 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_66 ap) 528 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_66 ap) 66 1 _
    (generated_state_progress_66 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_66 ap Hinput)).
qed.

op generated_state_67 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_66 ap) 528 (W16.of_int (1408)).

lemma generated_state_progress_67 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_67 ap) 67.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_66.
  have Hi : 0 <= 66 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 66).
  + rewrite /block /=; exact generated_valid_66.
  have Hcur : generated_block_input (generated_state_66 ap)
      (2 * block * 66) 1.
  + rewrite /block /=; exact (generated_state_input_66 ap Hinput).
  have Hr' : (coeff (W16.of_int (1408)) * Rinv) %% q = nth 0 generated_roots 66.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_66 ap) 66 1 (W16.of_int (1408))
    Hi Hv Hm (generated_state_progress_66 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_67.

qed.

lemma generated_state_call_66 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_66 ap /\ base = W64.of_int 528 /\ zeta_0 = (W16.of_int (1408)) ==>
    res = generated_state_67 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_66.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_66 ap) 528 1
    790 (W16.of_int (1408)) generated_valid_66 Hm (generated_state_input_66 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_67 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 536 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (536 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (536 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_67 : valid_base 536.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 67; smt().
qed.

lemma generated_twiddle_67 :
  in_qrange (W16.of_int (-1248)) /\ (coeff (W16.of_int (-1248)) * Rinv) %% q = 714.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_67 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_67 ap) 536 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_67 ap) 67 1 _
    (generated_state_progress_67 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_67 ap Hinput)).
qed.

op generated_state_68 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_67 ap) 536 (W16.of_int (-1248)).

lemma generated_state_progress_68 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_68 ap) 68.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_67.
  have Hi : 0 <= 67 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 67).
  + rewrite /block /=; exact generated_valid_67.
  have Hcur : generated_block_input (generated_state_67 ap)
      (2 * block * 67) 1.
  + rewrite /block /=; exact (generated_state_input_67 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1248)) * Rinv) %% q = nth 0 generated_roots 67.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_67 ap) 67 1 (W16.of_int (-1248))
    Hi Hv Hm (generated_state_progress_67 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_68.

qed.

lemma generated_state_call_67 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_67 ap /\ base = W64.of_int 536 /\ zeta_0 = (W16.of_int (-1248)) ==>
    res = generated_state_68 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_67.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_67 ap) 536 1
    714 (W16.of_int (-1248)) generated_valid_67 Hm (generated_state_input_67 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_68 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 544 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (544 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (544 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_68 : valid_base 544.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 68; smt().
qed.

lemma generated_twiddle_68 :
  in_qrange (W16.of_int (400)) /\ (coeff (W16.of_int (400)) * Rinv) %% q = 303.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_68 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_68 ap) 544 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_68 ap) 68 1 _
    (generated_state_progress_68 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_68 ap Hinput)).
qed.

op generated_state_69 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_68 ap) 544 (W16.of_int (400)).

lemma generated_state_progress_69 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_69 ap) 69.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_68.
  have Hi : 0 <= 68 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 68).
  + rewrite /block /=; exact generated_valid_68.
  have Hcur : generated_block_input (generated_state_68 ap)
      (2 * block * 68) 1.
  + rewrite /block /=; exact (generated_state_input_68 ap Hinput).
  have Hr' : (coeff (W16.of_int (400)) * Rinv) %% q = nth 0 generated_roots 68.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_68 ap) 68 1 (W16.of_int (400))
    Hi Hv Hm (generated_state_progress_68 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_69.

qed.

lemma generated_state_call_68 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_68 ap /\ base = W64.of_int 544 /\ zeta_0 = (W16.of_int (400)) ==>
    res = generated_state_69 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_68.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_68 ap) 544 1
    303 (W16.of_int (400)) generated_valid_68 Hm (generated_state_input_68 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_69 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 552 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (552 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (552 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_69 : valid_base 552.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 69; smt().
qed.

lemma generated_twiddle_69 :
  in_qrange (W16.of_int (274)) /\ (coeff (W16.of_int (274)) * Rinv) %% q = 3267.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_69 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_69 ap) 552 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_69 ap) 69 1 _
    (generated_state_progress_69 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_69 ap Hinput)).
qed.

op generated_state_70 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_69 ap) 552 (W16.of_int (274)).

lemma generated_state_progress_70 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_70 ap) 70.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_69.
  have Hi : 0 <= 69 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 69).
  + rewrite /block /=; exact generated_valid_69.
  have Hcur : generated_block_input (generated_state_69 ap)
      (2 * block * 69) 1.
  + rewrite /block /=; exact (generated_state_input_69 ap Hinput).
  have Hr' : (coeff (W16.of_int (274)) * Rinv) %% q = nth 0 generated_roots 69.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_69 ap) 69 1 (W16.of_int (274))
    Hi Hv Hm (generated_state_progress_69 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_70.

qed.

lemma generated_state_call_69 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_69 ap /\ base = W64.of_int 552 /\ zeta_0 = (W16.of_int (274)) ==>
    res = generated_state_70 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_69.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_69 ap) 552 1
    3267 (W16.of_int (274)) generated_valid_69 Hm (generated_state_input_69 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_70 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 560 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (560 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (560 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_70 : valid_base 560.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 70; smt().
qed.

lemma generated_twiddle_70 :
  in_qrange (W16.of_int (-1543)) /\ (coeff (W16.of_int (-1543)) * Rinv) %% q = 1398.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_70 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_70 ap) 560 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_70 ap) 70 1 _
    (generated_state_progress_70 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_70 ap Hinput)).
qed.

op generated_state_71 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_70 ap) 560 (W16.of_int (-1543)).

lemma generated_state_progress_71 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_71 ap) 71.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_70.
  have Hi : 0 <= 70 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 70).
  + rewrite /block /=; exact generated_valid_70.
  have Hcur : generated_block_input (generated_state_70 ap)
      (2 * block * 70) 1.
  + rewrite /block /=; exact (generated_state_input_70 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1543)) * Rinv) %% q = nth 0 generated_roots 70.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_70 ap) 70 1 (W16.of_int (-1543))
    Hi Hv Hm (generated_state_progress_70 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_71.

qed.

lemma generated_state_call_70 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_70 ap /\ base = W64.of_int 560 /\ zeta_0 = (W16.of_int (-1543)) ==>
    res = generated_state_71 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_70.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_70 ap) 560 1
    1398 (W16.of_int (-1543)) generated_valid_70 Hm (generated_state_input_70 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_71 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 568 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (568 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (568 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_71 : valid_base 568.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 71; smt().
qed.

lemma generated_twiddle_71 :
  in_qrange (W16.of_int (32)) /\ (coeff (W16.of_int (32)) * Rinv) %% q = 2375.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_71 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_71 ap) 568 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_71 ap) 71 1 _
    (generated_state_progress_71 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_71 ap Hinput)).
qed.

op generated_state_72 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_71 ap) 568 (W16.of_int (32)).

lemma generated_state_progress_72 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_72 ap) 72.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_71.
  have Hi : 0 <= 71 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 71).
  + rewrite /block /=; exact generated_valid_71.
  have Hcur : generated_block_input (generated_state_71 ap)
      (2 * block * 71) 1.
  + rewrite /block /=; exact (generated_state_input_71 ap Hinput).
  have Hr' : (coeff (W16.of_int (32)) * Rinv) %% q = nth 0 generated_roots 71.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_71 ap) 71 1 (W16.of_int (32))
    Hi Hv Hm (generated_state_progress_71 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_72.

qed.

lemma generated_state_call_71 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_71 ap /\ base = W64.of_int 568 /\ zeta_0 = (W16.of_int (32)) ==>
    res = generated_state_72 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_71.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_71 ap) 568 1
    2375 (W16.of_int (32)) generated_valid_71 Hm (generated_state_input_71 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_72 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 576 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (576 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (576 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_72 : valid_base 576.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 72; smt().
qed.

lemma generated_twiddle_72 :
  in_qrange (W16.of_int (-1550)) /\ (coeff (W16.of_int (-1550)) * Rinv) %% q = 2715.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_72 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_72 ap) 576 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_72 ap) 72 1 _
    (generated_state_progress_72 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_72 ap Hinput)).
qed.

op generated_state_73 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_72 ap) 576 (W16.of_int (-1550)).

lemma generated_state_progress_73 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_73 ap) 73.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_72.
  have Hi : 0 <= 72 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 72).
  + rewrite /block /=; exact generated_valid_72.
  have Hcur : generated_block_input (generated_state_72 ap)
      (2 * block * 72) 1.
  + rewrite /block /=; exact (generated_state_input_72 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1550)) * Rinv) %% q = nth 0 generated_roots 72.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_72 ap) 72 1 (W16.of_int (-1550))
    Hi Hv Hm (generated_state_progress_72 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_73.

qed.

lemma generated_state_call_72 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_72 ap /\ base = W64.of_int 576 /\ zeta_0 = (W16.of_int (-1550)) ==>
    res = generated_state_73 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_72.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_72 ap) 576 1
    2715 (W16.of_int (-1550)) generated_valid_72 Hm (generated_state_input_72 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_73 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 584 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (584 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (584 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_73 : valid_base 584.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 73; smt().
qed.

lemma generated_twiddle_73 :
  in_qrange (W16.of_int (1531)) /\ (coeff (W16.of_int (1531)) * Rinv) %% q = 3329.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_73 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_73 ap) 584 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_73 ap) 73 1 _
    (generated_state_progress_73 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_73 ap Hinput)).
qed.

op generated_state_74 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_73 ap) 584 (W16.of_int (1531)).

lemma generated_state_progress_74 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_74 ap) 74.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_73.
  have Hi : 0 <= 73 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 73).
  + rewrite /block /=; exact generated_valid_73.
  have Hcur : generated_block_input (generated_state_73 ap)
      (2 * block * 73) 1.
  + rewrite /block /=; exact (generated_state_input_73 ap Hinput).
  have Hr' : (coeff (W16.of_int (1531)) * Rinv) %% q = nth 0 generated_roots 73.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_73 ap) 73 1 (W16.of_int (1531))
    Hi Hv Hm (generated_state_progress_73 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_74.

qed.

lemma generated_state_call_73 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_73 ap /\ base = W64.of_int 584 /\ zeta_0 = (W16.of_int (1531)) ==>
    res = generated_state_74 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_73.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_73 ap) 584 1
    3329 (W16.of_int (1531)) generated_valid_73 Hm (generated_state_input_73 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_74 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 592 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (592 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (592 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_74 : valid_base 592.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 74; smt().
qed.

lemma generated_twiddle_74 :
  in_qrange (W16.of_int (-1367)) /\ (coeff (W16.of_int (-1367)) * Rinv) %% q = 2361.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_74 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_74 ap) 592 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_74 ap) 74 1 _
    (generated_state_progress_74 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_74 ap Hinput)).
qed.

op generated_state_75 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_74 ap) 592 (W16.of_int (-1367)).

lemma generated_state_progress_75 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_75 ap) 75.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_74.
  have Hi : 0 <= 74 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 74).
  + rewrite /block /=; exact generated_valid_74.
  have Hcur : generated_block_input (generated_state_74 ap)
      (2 * block * 74) 1.
  + rewrite /block /=; exact (generated_state_input_74 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1367)) * Rinv) %% q = nth 0 generated_roots 74.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_74 ap) 74 1 (W16.of_int (-1367))
    Hi Hv Hm (generated_state_progress_74 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_75.

qed.

lemma generated_state_call_74 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_74 ap /\ base = W64.of_int 592 /\ zeta_0 = (W16.of_int (-1367)) ==>
    res = generated_state_75 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_74.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_74 ap) 592 1
    2361 (W16.of_int (-1367)) generated_valid_74 Hm (generated_state_input_74 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_75 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 600 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (600 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (600 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_75 : valid_base 600.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 75; smt().
qed.

lemma generated_twiddle_75 :
  in_qrange (W16.of_int (-124)) /\ (coeff (W16.of_int (-124)) * Rinv) %% q = 1600.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_75 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_75 ap) 600 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_75 ap) 75 1 _
    (generated_state_progress_75 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_75 ap Hinput)).
qed.

op generated_state_76 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_75 ap) 600 (W16.of_int (-124)).

lemma generated_state_progress_76 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_76 ap) 76.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_75.
  have Hi : 0 <= 75 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 75).
  + rewrite /block /=; exact generated_valid_75.
  have Hcur : generated_block_input (generated_state_75 ap)
      (2 * block * 75) 1.
  + rewrite /block /=; exact (generated_state_input_75 ap Hinput).
  have Hr' : (coeff (W16.of_int (-124)) * Rinv) %% q = nth 0 generated_roots 75.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_75 ap) 75 1 (W16.of_int (-124))
    Hi Hv Hm (generated_state_progress_75 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_76.

qed.

lemma generated_state_call_75 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_75 ap /\ base = W64.of_int 600 /\ zeta_0 = (W16.of_int (-124)) ==>
    res = generated_state_76 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_75.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_75 ap) 600 1
    1600 (W16.of_int (-124)) generated_valid_75 Hm (generated_state_input_75 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_76 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 608 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (608 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (608 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_76 : valid_base 608.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 76; smt().
qed.

lemma generated_twiddle_76 :
  in_qrange (W16.of_int (1458)) /\ (coeff (W16.of_int (1458)) * Rinv) %% q = 1260.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_76 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_76 ap) 608 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_76 ap) 76 1 _
    (generated_state_progress_76 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_76 ap Hinput)).
qed.

op generated_state_77 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_76 ap) 608 (W16.of_int (1458)).

lemma generated_state_progress_77 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_77 ap) 77.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_76.
  have Hi : 0 <= 76 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 76).
  + rewrite /block /=; exact generated_valid_76.
  have Hcur : generated_block_input (generated_state_76 ap)
      (2 * block * 76) 1.
  + rewrite /block /=; exact (generated_state_input_76 ap Hinput).
  have Hr' : (coeff (W16.of_int (1458)) * Rinv) %% q = nth 0 generated_roots 76.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_76 ap) 76 1 (W16.of_int (1458))
    Hi Hv Hm (generated_state_progress_76 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_77.

qed.

lemma generated_state_call_76 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_76 ap /\ base = W64.of_int 608 /\ zeta_0 = (W16.of_int (1458)) ==>
    res = generated_state_77 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_76.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_76 ap) 608 1
    1260 (W16.of_int (1458)) generated_valid_76 Hm (generated_state_input_76 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_77 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 616 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (616 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (616 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_77 : valid_base 616.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 77; smt().
qed.

lemma generated_twiddle_77 :
  in_qrange (W16.of_int (1379)) /\ (coeff (W16.of_int (1379)) * Rinv) %% q = 3283.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_77 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_77 ap) 616 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_77 ap) 77 1 _
    (generated_state_progress_77 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_77 ap Hinput)).
qed.

op generated_state_78 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_77 ap) 616 (W16.of_int (1379)).

lemma generated_state_progress_78 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_78 ap) 78.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_77.
  have Hi : 0 <= 77 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 77).
  + rewrite /block /=; exact generated_valid_77.
  have Hcur : generated_block_input (generated_state_77 ap)
      (2 * block * 77) 1.
  + rewrite /block /=; exact (generated_state_input_77 ap Hinput).
  have Hr' : (coeff (W16.of_int (1379)) * Rinv) %% q = nth 0 generated_roots 77.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_77 ap) 77 1 (W16.of_int (1379))
    Hi Hv Hm (generated_state_progress_77 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_78.

qed.

lemma generated_state_call_77 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_77 ap /\ base = W64.of_int 616 /\ zeta_0 = (W16.of_int (1379)) ==>
    res = generated_state_78 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_77.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_77 ap) 616 1
    3283 (W16.of_int (1379)) generated_valid_77 Hm (generated_state_input_77 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_78 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 624 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (624 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (624 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_78 : valid_base 624.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 78; smt().
qed.

lemma generated_twiddle_78 :
  in_qrange (W16.of_int (-940)) /\ (coeff (W16.of_int (-940)) * Rinv) %% q = 1535.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_78 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_78 ap) 624 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_78 ap) 78 1 _
    (generated_state_progress_78 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_78 ap Hinput)).
qed.

op generated_state_79 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_78 ap) 624 (W16.of_int (-940)).

lemma generated_state_progress_79 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_79 ap) 79.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_78.
  have Hi : 0 <= 78 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 78).
  + rewrite /block /=; exact generated_valid_78.
  have Hcur : generated_block_input (generated_state_78 ap)
      (2 * block * 78) 1.
  + rewrite /block /=; exact (generated_state_input_78 ap Hinput).
  have Hr' : (coeff (W16.of_int (-940)) * Rinv) %% q = nth 0 generated_roots 78.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_78 ap) 78 1 (W16.of_int (-940))
    Hi Hv Hm (generated_state_progress_78 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_79.

qed.

lemma generated_state_call_78 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_78 ap /\ base = W64.of_int 624 /\ zeta_0 = (W16.of_int (-940)) ==>
    res = generated_state_79 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_78.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_78 ap) 624 1
    1535 (W16.of_int (-940)) generated_valid_78 Hm (generated_state_input_78 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_79 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 632 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (632 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (632 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_79 : valid_base 632.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 79; smt().
qed.

lemma generated_twiddle_79 :
  in_qrange (W16.of_int (-1681)) /\ (coeff (W16.of_int (-1681)) * Rinv) %% q = 2175.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_79 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_79 ap) 632 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_79 ap) 79 1 _
    (generated_state_progress_79 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_79 ap Hinput)).
qed.

op generated_state_80 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_79 ap) 632 (W16.of_int (-1681)).

lemma generated_state_progress_80 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_80 ap) 80.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_79.
  have Hi : 0 <= 79 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 79).
  + rewrite /block /=; exact generated_valid_79.
  have Hcur : generated_block_input (generated_state_79 ap)
      (2 * block * 79) 1.
  + rewrite /block /=; exact (generated_state_input_79 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1681)) * Rinv) %% q = nth 0 generated_roots 79.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_79 ap) 79 1 (W16.of_int (-1681))
    Hi Hv Hm (generated_state_progress_79 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_80.

qed.

lemma generated_state_call_79 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_79 ap /\ base = W64.of_int 632 /\ zeta_0 = (W16.of_int (-1681)) ==>
    res = generated_state_80 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_79.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_79 ap) 632 1
    2175 (W16.of_int (-1681)) generated_valid_79 Hm (generated_state_input_79 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_80 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 640 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (640 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (640 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_80 : valid_base 640.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 80; smt().
qed.

lemma generated_twiddle_80 :
  in_qrange (W16.of_int (22)) /\ (coeff (W16.of_int (22)) * Rinv) %% q = 2281.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_80 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_80 ap) 640 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_80 ap) 80 1 _
    (generated_state_progress_80 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_80 ap Hinput)).
qed.

op generated_state_81 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_80 ap) 640 (W16.of_int (22)).

lemma generated_state_progress_81 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_81 ap) 81.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_80.
  have Hi : 0 <= 80 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 80).
  + rewrite /block /=; exact generated_valid_80.
  have Hcur : generated_block_input (generated_state_80 ap)
      (2 * block * 80) 1.
  + rewrite /block /=; exact (generated_state_input_80 ap Hinput).
  have Hr' : (coeff (W16.of_int (22)) * Rinv) %% q = nth 0 generated_roots 80.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_80 ap) 80 1 (W16.of_int (22))
    Hi Hv Hm (generated_state_progress_80 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_81.

qed.

lemma generated_state_call_80 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_80 ap /\ base = W64.of_int 640 /\ zeta_0 = (W16.of_int (22)) ==>
    res = generated_state_81 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_80.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_80 ap) 640 1
    2281 (W16.of_int (22)) generated_valid_80 Hm (generated_state_input_80 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_81 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 648 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (648 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (648 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_81 : valid_base 648.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 81; smt().
qed.

lemma generated_twiddle_81 :
  in_qrange (W16.of_int (1709)) /\ (coeff (W16.of_int (1709)) * Rinv) %% q = 2928.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_81 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_81 ap) 648 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_81 ap) 81 1 _
    (generated_state_progress_81 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_81 ap Hinput)).
qed.

op generated_state_82 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_81 ap) 648 (W16.of_int (1709)).

lemma generated_state_progress_82 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_82 ap) 82.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_81.
  have Hi : 0 <= 81 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 81).
  + rewrite /block /=; exact generated_valid_81.
  have Hcur : generated_block_input (generated_state_81 ap)
      (2 * block * 81) 1.
  + rewrite /block /=; exact (generated_state_input_81 ap Hinput).
  have Hr' : (coeff (W16.of_int (1709)) * Rinv) %% q = nth 0 generated_roots 81.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_81 ap) 81 1 (W16.of_int (1709))
    Hi Hv Hm (generated_state_progress_81 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_82.

qed.

lemma generated_state_call_81 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_81 ap /\ base = W64.of_int 648 /\ zeta_0 = (W16.of_int (1709)) ==>
    res = generated_state_82 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_81.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_81 ap) 648 1
    2928 (W16.of_int (1709)) generated_valid_81 Hm (generated_state_input_81 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_82 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 656 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (656 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (656 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_82 : valid_base 656.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 82; smt().
qed.

lemma generated_twiddle_82 :
  in_qrange (W16.of_int (-275)) /\ (coeff (W16.of_int (-275)) * Rinv) %% q = 872.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_82 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_82 ap) 656 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_82 ap) 82 1 _
    (generated_state_progress_82 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_82 ap Hinput)).
qed.

op generated_state_83 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_82 ap) 656 (W16.of_int (-275)).

lemma generated_state_progress_83 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_83 ap) 83.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_82.
  have Hi : 0 <= 82 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 82).
  + rewrite /block /=; exact generated_valid_82.
  have Hcur : generated_block_input (generated_state_82 ap)
      (2 * block * 82) 1.
  + rewrite /block /=; exact (generated_state_input_82 ap Hinput).
  have Hr' : (coeff (W16.of_int (-275)) * Rinv) %% q = nth 0 generated_roots 82.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_82 ap) 82 1 (W16.of_int (-275))
    Hi Hv Hm (generated_state_progress_82 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_83.

qed.

lemma generated_state_call_82 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_82 ap /\ base = W64.of_int 656 /\ zeta_0 = (W16.of_int (-275)) ==>
    res = generated_state_83 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_82.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_82 ap) 656 1
    872 (W16.of_int (-275)) generated_valid_82 Hm (generated_state_input_82 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_83 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 664 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (664 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (664 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_83 : valid_base 664.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 83; smt().
qed.

lemma generated_twiddle_83 :
  in_qrange (W16.of_int (1108)) /\ (coeff (W16.of_int (1108)) * Rinv) %% q = 1427.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_83 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_83 ap) 664 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_83 ap) 83 1 _
    (generated_state_progress_83 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_83 ap Hinput)).
qed.

op generated_state_84 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_83 ap) 664 (W16.of_int (1108)).

lemma generated_state_progress_84 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_84 ap) 84.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_83.
  have Hi : 0 <= 83 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 83).
  + rewrite /block /=; exact generated_valid_83.
  have Hcur : generated_block_input (generated_state_83 ap)
      (2 * block * 83) 1.
  + rewrite /block /=; exact (generated_state_input_83 ap Hinput).
  have Hr' : (coeff (W16.of_int (1108)) * Rinv) %% q = nth 0 generated_roots 83.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_83 ap) 83 1 (W16.of_int (1108))
    Hi Hv Hm (generated_state_progress_83 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_84.

qed.

lemma generated_state_call_83 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_83 ap /\ base = W64.of_int 664 /\ zeta_0 = (W16.of_int (1108)) ==>
    res = generated_state_84 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_83.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_83 ap) 664 1
    1427 (W16.of_int (1108)) generated_valid_83 Hm (generated_state_input_83 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_84 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 672 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (672 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (672 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_84 : valid_base 672.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 84; smt().
qed.

lemma generated_twiddle_84 :
  in_qrange (W16.of_int (354)) /\ (coeff (W16.of_int (354)) * Rinv) %% q = 562.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_84 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_84 ap) 672 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_84 ap) 84 1 _
    (generated_state_progress_84 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_84 ap Hinput)).
qed.

op generated_state_85 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_84 ap) 672 (W16.of_int (354)).

lemma generated_state_progress_85 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_85 ap) 85.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_84.
  have Hi : 0 <= 84 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 84).
  + rewrite /block /=; exact generated_valid_84.
  have Hcur : generated_block_input (generated_state_84 ap)
      (2 * block * 84) 1.
  + rewrite /block /=; exact (generated_state_input_84 ap Hinput).
  have Hr' : (coeff (W16.of_int (354)) * Rinv) %% q = nth 0 generated_roots 84.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_84 ap) 84 1 (W16.of_int (354))
    Hi Hv Hm (generated_state_progress_84 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_85.

qed.

lemma generated_state_call_84 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_84 ap /\ base = W64.of_int 672 /\ zeta_0 = (W16.of_int (354)) ==>
    res = generated_state_85 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_84.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_84 ap) 672 1
    562 (W16.of_int (354)) generated_valid_84 Hm (generated_state_input_84 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_85 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 680 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (680 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (680 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_85 : valid_base 680.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 85; smt().
qed.

lemma generated_twiddle_85 :
  in_qrange (W16.of_int (-1728)) /\ (coeff (W16.of_int (-1728)) * Rinv) %% q = 3116.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_85 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_85 ap) 680 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_85 ap) 85 1 _
    (generated_state_progress_85 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_85 ap Hinput)).
qed.

op generated_state_86 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_85 ap) 680 (W16.of_int (-1728)).

lemma generated_state_progress_86 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_86 ap) 86.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_85.
  have Hi : 0 <= 85 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 85).
  + rewrite /block /=; exact generated_valid_85.
  have Hcur : generated_block_input (generated_state_85 ap)
      (2 * block * 85) 1.
  + rewrite /block /=; exact (generated_state_input_85 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1728)) * Rinv) %% q = nth 0 generated_roots 85.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_85 ap) 85 1 (W16.of_int (-1728))
    Hi Hv Hm (generated_state_progress_85 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_86.

qed.

lemma generated_state_call_85 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_85 ap /\ base = W64.of_int 680 /\ zeta_0 = (W16.of_int (-1728)) ==>
    res = generated_state_86 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_85.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_85 ap) 680 1
    3116 (W16.of_int (-1728)) generated_valid_85 Hm (generated_state_input_85 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_86 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 688 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (688 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (688 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_86 : valid_base 688.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 86; smt().
qed.

lemma generated_twiddle_86 :
  in_qrange (W16.of_int (-968)) /\ (coeff (W16.of_int (-968)) * Rinv) %% q = 3346.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_86 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_86 ap) 688 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_86 ap) 86 1 _
    (generated_state_progress_86 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_86 ap Hinput)).
qed.

op generated_state_87 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_86 ap) 688 (W16.of_int (-968)).

lemma generated_state_progress_87 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_87 ap) 87.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_86.
  have Hi : 0 <= 86 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 86).
  + rewrite /block /=; exact generated_valid_86.
  have Hcur : generated_block_input (generated_state_86 ap)
      (2 * block * 86) 1.
  + rewrite /block /=; exact (generated_state_input_86 ap Hinput).
  have Hr' : (coeff (W16.of_int (-968)) * Rinv) %% q = nth 0 generated_roots 86.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_86 ap) 86 1 (W16.of_int (-968))
    Hi Hv Hm (generated_state_progress_86 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_87.

qed.

lemma generated_state_call_86 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_86 ap /\ base = W64.of_int 688 /\ zeta_0 = (W16.of_int (-968)) ==>
    res = generated_state_87 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_86.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_86 ap) 688 1
    3346 (W16.of_int (-968)) generated_valid_86 Hm (generated_state_input_86 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_87 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 696 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (696 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (696 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_87 : valid_base 696.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 87; smt().
qed.

lemma generated_twiddle_87 :
  in_qrange (W16.of_int (858)) /\ (coeff (W16.of_int (858)) * Rinv) %% q = 2534.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_87 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_87 ap) 696 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_87 ap) 87 1 _
    (generated_state_progress_87 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_87 ap Hinput)).
qed.

op generated_state_88 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_87 ap) 696 (W16.of_int (858)).

lemma generated_state_progress_88 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_88 ap) 88.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_87.
  have Hi : 0 <= 87 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 87).
  + rewrite /block /=; exact generated_valid_87.
  have Hcur : generated_block_input (generated_state_87 ap)
      (2 * block * 87) 1.
  + rewrite /block /=; exact (generated_state_input_87 ap Hinput).
  have Hr' : (coeff (W16.of_int (858)) * Rinv) %% q = nth 0 generated_roots 87.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_87 ap) 87 1 (W16.of_int (858))
    Hi Hv Hm (generated_state_progress_87 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_88.

qed.

lemma generated_state_call_87 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_87 ap /\ base = W64.of_int 696 /\ zeta_0 = (W16.of_int (858)) ==>
    res = generated_state_88 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_87.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_87 ap) 696 1
    2534 (W16.of_int (858)) generated_valid_87 Hm (generated_state_input_87 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_88 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 704 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (704 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (704 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_88 : valid_base 704.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 88; smt().
qed.

lemma generated_twiddle_88 :
  in_qrange (W16.of_int (1221)) /\ (coeff (W16.of_int (1221)) * Rinv) %% q = 415.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_88 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_88 ap) 704 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_88 ap) 88 1 _
    (generated_state_progress_88 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_88 ap Hinput)).
qed.

op generated_state_89 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_88 ap) 704 (W16.of_int (1221)).

lemma generated_state_progress_89 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_89 ap) 89.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_88.
  have Hi : 0 <= 88 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 88).
  + rewrite /block /=; exact generated_valid_88.
  have Hcur : generated_block_input (generated_state_88 ap)
      (2 * block * 88) 1.
  + rewrite /block /=; exact (generated_state_input_88 ap Hinput).
  have Hr' : (coeff (W16.of_int (1221)) * Rinv) %% q = nth 0 generated_roots 88.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_88 ap) 88 1 (W16.of_int (1221))
    Hi Hv Hm (generated_state_progress_88 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_89.

qed.

lemma generated_state_call_88 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_88 ap /\ base = W64.of_int 704 /\ zeta_0 = (W16.of_int (1221)) ==>
    res = generated_state_89 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_88.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_88 ap) 704 1
    415 (W16.of_int (1221)) generated_valid_88 Hm (generated_state_input_88 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_89 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 712 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (712 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (712 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_89 : valid_base 712.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 89; smt().
qed.

lemma generated_twiddle_89 :
  in_qrange (W16.of_int (-218)) /\ (coeff (W16.of_int (-218)) * Rinv) %% q = 25.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_89 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_89 ap) 712 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_89 ap) 89 1 _
    (generated_state_progress_89 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_89 ap Hinput)).
qed.

op generated_state_90 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_89 ap) 712 (W16.of_int (-218)).

lemma generated_state_progress_90 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_90 ap) 90.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_89.
  have Hi : 0 <= 89 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 89).
  + rewrite /block /=; exact generated_valid_89.
  have Hcur : generated_block_input (generated_state_89 ap)
      (2 * block * 89) 1.
  + rewrite /block /=; exact (generated_state_input_89 ap Hinput).
  have Hr' : (coeff (W16.of_int (-218)) * Rinv) %% q = nth 0 generated_roots 89.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_89 ap) 89 1 (W16.of_int (-218))
    Hi Hv Hm (generated_state_progress_89 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_90.

qed.

lemma generated_state_call_89 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_89 ap /\ base = W64.of_int 712 /\ zeta_0 = (W16.of_int (-218)) ==>
    res = generated_state_90 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_89.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_89 ap) 712 1
    25 (W16.of_int (-218)) generated_valid_89 Hm (generated_state_input_89 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_90 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 720 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (720 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (720 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_90 : valid_base 720.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 90; smt().
qed.

lemma generated_twiddle_90 :
  in_qrange (W16.of_int (294)) /\ (coeff (W16.of_int (294)) * Rinv) %% q = 3455.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_90 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_90 ap) 720 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_90 ap) 90 1 _
    (generated_state_progress_90 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_90 ap Hinput)).
qed.

op generated_state_91 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_90 ap) 720 (W16.of_int (294)).

lemma generated_state_progress_91 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_91 ap) 91.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_90.
  have Hi : 0 <= 90 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 90).
  + rewrite /block /=; exact generated_valid_90.
  have Hcur : generated_block_input (generated_state_90 ap)
      (2 * block * 90) 1.
  + rewrite /block /=; exact (generated_state_input_90 ap Hinput).
  have Hr' : (coeff (W16.of_int (294)) * Rinv) %% q = nth 0 generated_roots 90.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_90 ap) 90 1 (W16.of_int (294))
    Hi Hv Hm (generated_state_progress_90 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_91.

qed.

lemma generated_state_call_90 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_90 ap /\ base = W64.of_int 720 /\ zeta_0 = (W16.of_int (294)) ==>
    res = generated_state_91 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_90.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_90 ap) 720 1
    3455 (W16.of_int (294)) generated_valid_90 Hm (generated_state_input_90 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_91 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 728 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (728 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (728 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_91 : valid_base 728.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 91; smt().
qed.

lemma generated_twiddle_91 :
  in_qrange (W16.of_int (-732)) /\ (coeff (W16.of_int (-732)) * Rinv) %% q = 1416.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_91 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_91 ap) 728 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_91 ap) 91 1 _
    (generated_state_progress_91 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_91 ap Hinput)).
qed.

op generated_state_92 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_91 ap) 728 (W16.of_int (-732)).

lemma generated_state_progress_92 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_92 ap) 92.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_91.
  have Hi : 0 <= 91 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 91).
  + rewrite /block /=; exact generated_valid_91.
  have Hcur : generated_block_input (generated_state_91 ap)
      (2 * block * 91) 1.
  + rewrite /block /=; exact (generated_state_input_91 ap Hinput).
  have Hr' : (coeff (W16.of_int (-732)) * Rinv) %% q = nth 0 generated_roots 91.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_91 ap) 91 1 (W16.of_int (-732))
    Hi Hv Hm (generated_state_progress_91 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_92.

qed.

lemma generated_state_call_91 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_91 ap /\ base = W64.of_int 728 /\ zeta_0 = (W16.of_int (-732)) ==>
    res = generated_state_92 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_91.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_91 ap) 728 1
    1416 (W16.of_int (-732)) generated_valid_91 Hm (generated_state_input_91 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_92 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 736 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (736 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (736 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_92 : valid_base 736.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 92; smt().
qed.

lemma generated_twiddle_92 :
  in_qrange (W16.of_int (-1095)) /\ (coeff (W16.of_int (-1095)) * Rinv) %% q = 78.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_92 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_92 ap) 736 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_92 ap) 92 1 _
    (generated_state_progress_92 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_92 ap Hinput)).
qed.

op generated_state_93 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_92 ap) 736 (W16.of_int (-1095)).

lemma generated_state_progress_93 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_93 ap) 93.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_92.
  have Hi : 0 <= 92 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 92).
  + rewrite /block /=; exact generated_valid_92.
  have Hcur : generated_block_input (generated_state_92 ap)
      (2 * block * 92) 1.
  + rewrite /block /=; exact (generated_state_input_92 ap Hinput).
  have Hr' : (coeff (W16.of_int (-1095)) * Rinv) %% q = nth 0 generated_roots 92.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_92 ap) 92 1 (W16.of_int (-1095))
    Hi Hv Hm (generated_state_progress_92 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_93.

qed.

lemma generated_state_call_92 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_92 ap /\ base = W64.of_int 736 /\ zeta_0 = (W16.of_int (-1095)) ==>
    res = generated_state_93 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_92.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_92 ap) 736 1
    78 (W16.of_int (-1095)) generated_valid_92 Hm (generated_state_input_92 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_93 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 744 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (744 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (744 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_93 : valid_base 744.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 93; smt().
qed.

lemma generated_twiddle_93 :
  in_qrange (W16.of_int (892)) /\ (coeff (W16.of_int (892)) * Rinv) %% q = 88.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_93 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_93 ap) 744 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_93 ap) 93 1 _
    (generated_state_progress_93 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_93 ap Hinput)).
qed.

op generated_state_94 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_93 ap) 744 (W16.of_int (892)).

lemma generated_state_progress_94 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_94 ap) 94.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_93.
  have Hi : 0 <= 93 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 93).
  + rewrite /block /=; exact generated_valid_93.
  have Hcur : generated_block_input (generated_state_93 ap)
      (2 * block * 93) 1.
  + rewrite /block /=; exact (generated_state_input_93 ap Hinput).
  have Hr' : (coeff (W16.of_int (892)) * Rinv) %% q = nth 0 generated_roots 93.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_93 ap) 93 1 (W16.of_int (892))
    Hi Hv Hm (generated_state_progress_93 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_94.

qed.

lemma generated_state_call_93 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_93 ap /\ base = W64.of_int 744 /\ zeta_0 = (W16.of_int (892)) ==>
    res = generated_state_94 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_93.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_93 ap) 744 1
    88 (W16.of_int (892)) generated_valid_93 Hm (generated_state_input_93 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_94 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 752 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (752 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (752 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_94 : valid_base 752.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 94; smt().
qed.

lemma generated_twiddle_94 :
  in_qrange (W16.of_int (1588)) /\ (coeff (W16.of_int (1588)) * Rinv) %% q = 2482.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_94 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_94 ap) 752 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_94 ap) 94 1 _
    (generated_state_progress_94 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_94 ap Hinput)).
qed.

op generated_state_95 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_94 ap) 752 (W16.of_int (1588)).

lemma generated_state_progress_95 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_95 ap) 95.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_94.
  have Hi : 0 <= 94 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 94).
  + rewrite /block /=; exact generated_valid_94.
  have Hcur : generated_block_input (generated_state_94 ap)
      (2 * block * 94) 1.
  + rewrite /block /=; exact (generated_state_input_94 ap Hinput).
  have Hr' : (coeff (W16.of_int (1588)) * Rinv) %% q = nth 0 generated_roots 94.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_94 ap) 94 1 (W16.of_int (1588))
    Hi Hv Hm (generated_state_progress_94 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_95.

qed.

lemma generated_state_call_94 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_94 ap /\ base = W64.of_int 752 /\ zeta_0 = (W16.of_int (1588)) ==>
    res = generated_state_95 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_94.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_94 ap) 752 1
    2482 (W16.of_int (1588)) generated_valid_94 Hm (generated_state_input_94 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_input_block_95 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input ap 760 1.
proof.
  rewrite /NTRUMixedRadix2Adapter.centered_input /generated_block_input.
  move=> Hinput k Hk.
  have Hlo := Hinput (760 + k) _; first rewrite /block in Hk; smt().
  have Hhi := Hinput (760 + block + k) _;
    first rewrite /block in Hk; rewrite /block; smt().
  move: Hlo Hhi; rewrite /block /q /=; smt().
qed.

lemma generated_valid_95 : valid_base 760.
proof.
  rewrite /valid_base /double_block /nblocks.
  exists 95; smt().
qed.

lemma generated_twiddle_95 :
  in_qrange (W16.of_int (-779)) /\ (coeff (W16.of_int (-779)) * Rinv) %% q = 2357.
proof.
  by rewrite /in_qrange /coeff W16.of_sintK /W16.smod /q /Rinv /=.
qed.

lemma generated_state_input_95 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_block_input (generated_state_95 ap) 760 1.
proof.
  move=> Hinput.
  have H := generated_future_input ap (generated_state_95 ap) 95 1 _
    (generated_state_progress_95 ap Hinput); first smt().
  rewrite /block /= in H.
  exact (H (generated_input_block_95 ap Hinput)).
qed.

op generated_state_96 (ap : W16.t Array768.t) =
  radix2_4_block_spec (generated_state_95 ap) 760 (W16.of_int (-779)).

lemma generated_state_progress_96 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap => generated_progress ap (generated_state_96 ap) 96.
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_95.
  have Hi : 0 <= 95 < 96 by smt().
  have Hm : 0 < 1 <= 5 by smt().
  have Hv : valid_base (2 * block * 95).
  + rewrite /block /=; exact generated_valid_95.
  have Hcur : generated_block_input (generated_state_95 ap)
      (2 * block * 95) 1.
  + rewrite /block /=; exact (generated_state_input_95 ap Hinput).
  have Hr' : (coeff (W16.of_int (-779)) * Rinv) %% q = nth 0 generated_roots 95.
  + by rewrite /generated_roots /=.
  have H := generated_progress_step ap (generated_state_95 ap) 95 1 (W16.of_int (-779))
    Hi Hv Hm (generated_state_progress_95 ap Hinput) Hcur Hz Hr'.
  move: H; by rewrite /block /= /generated_state_96.

qed.

lemma generated_state_call_95 (ap : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input ap =>
  hoare [NTRUPlus768NTTRadix2_4.M.__radix2_4_block :
    rp = generated_state_95 ap /\ base = W64.of_int 760 /\ zeta_0 = (W16.of_int (-779)) ==>
    res = generated_state_96 ap].
proof.
  move=> Hinput.
  have [Hz Hr] := generated_twiddle_95.
  have Hm : 0 < 1 <= 5 by smt().
  conseq (generated_block_functional (generated_state_95 ap) 760 1
    2357 (W16.of_int (-779)) generated_valid_95 Hm (generated_state_input_95 ap Hinput) Hz Hr)
    => />.
qed.

lemma generated_stage_functional (rp0 : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input rp0 =>
  hoare [NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 : rp = rp0 ==> generated_stage rp0 res].
proof.
  move=> Hinput.
  have Hrun : hoare [NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 : rp = rp0 ==> res = generated_state_96 rp0].
  + proc.
    seq 1 : (rp = rp0); first by auto.
    call (generated_state_call_95 rp0 Hinput).
    call (generated_state_call_94 rp0 Hinput).
    call (generated_state_call_93 rp0 Hinput).
    call (generated_state_call_92 rp0 Hinput).
    call (generated_state_call_91 rp0 Hinput).
    call (generated_state_call_90 rp0 Hinput).
    call (generated_state_call_89 rp0 Hinput).
    call (generated_state_call_88 rp0 Hinput).
    call (generated_state_call_87 rp0 Hinput).
    call (generated_state_call_86 rp0 Hinput).
    call (generated_state_call_85 rp0 Hinput).
    call (generated_state_call_84 rp0 Hinput).
    call (generated_state_call_83 rp0 Hinput).
    call (generated_state_call_82 rp0 Hinput).
    call (generated_state_call_81 rp0 Hinput).
    call (generated_state_call_80 rp0 Hinput).
    call (generated_state_call_79 rp0 Hinput).
    call (generated_state_call_78 rp0 Hinput).
    call (generated_state_call_77 rp0 Hinput).
    call (generated_state_call_76 rp0 Hinput).
    call (generated_state_call_75 rp0 Hinput).
    call (generated_state_call_74 rp0 Hinput).
    call (generated_state_call_73 rp0 Hinput).
    call (generated_state_call_72 rp0 Hinput).
    call (generated_state_call_71 rp0 Hinput).
    call (generated_state_call_70 rp0 Hinput).
    call (generated_state_call_69 rp0 Hinput).
    call (generated_state_call_68 rp0 Hinput).
    call (generated_state_call_67 rp0 Hinput).
    call (generated_state_call_66 rp0 Hinput).
    call (generated_state_call_65 rp0 Hinput).
    call (generated_state_call_64 rp0 Hinput).
    call (generated_state_call_63 rp0 Hinput).
    call (generated_state_call_62 rp0 Hinput).
    call (generated_state_call_61 rp0 Hinput).
    call (generated_state_call_60 rp0 Hinput).
    call (generated_state_call_59 rp0 Hinput).
    call (generated_state_call_58 rp0 Hinput).
    call (generated_state_call_57 rp0 Hinput).
    call (generated_state_call_56 rp0 Hinput).
    call (generated_state_call_55 rp0 Hinput).
    call (generated_state_call_54 rp0 Hinput).
    call (generated_state_call_53 rp0 Hinput).
    call (generated_state_call_52 rp0 Hinput).
    call (generated_state_call_51 rp0 Hinput).
    call (generated_state_call_50 rp0 Hinput).
    call (generated_state_call_49 rp0 Hinput).
    call (generated_state_call_48 rp0 Hinput).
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
  exact (generated_state_progress_96 rp0 Hinput).
qed.

lemma generated_stage_lossless : islossless NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4.
proof.
  proc.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  call radix2_4_block_lossless.
  auto.
qed.

lemma generated_stage_total (rp0 : W16.t Array768.t) :
  NTRUMixedRadix2Adapter.centered_input rp0 =>
  phoare [NTRUPlus768NTTRadix2_4.M.jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 : rp = rp0 ==> generated_stage rp0 res] = 1%r.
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
  Shared.stage ap rp 4 96 (fun b => nth 0 generated_roots b).
proof.
by rewrite /generated_stage /generated_prefix /generated_pair
  /Shared.stage /Shared.prefix /Shared.pair /block.
qed.

lemma generated_stage_centered (ap rp:W16.t Array768.t) :
  generated_stage ap rp => NTRUMixedRadix2Adapter.centered_input rp.
proof.
move=> Hstage j Hj.
have Hb : 0<=j %/ 8<96 by smt(divz_ge0 ltz_divLR).
have Hr : 0<=j %% 8<8 by smt(modz_ge0 ltz_pmod).
have E := divz_eq j 8.
case (j %% 8<4) => Hside.
+ have H := Hstage (j %/ 8) Hb (j %% 8) _;
    first by rewrite /block; smt().
  move: H; rewrite /generated_pair /block /=; smt().
have H := Hstage (j %/ 8) Hb (j %% 8-4) _;
  first by rewrite /block; smt().
move: H; rewrite /generated_pair /block /=; smt().
qed.
