(* Independent quartic leaf order; not a CRT inverse theorem. *)
require import AllCore IntDiv List Ring.
import Ring.IntID.

op reverse5 (i:int) : int =
  (i %% 2)*16 + ((i %/ 2) %% 2)*8 + ((i %/ 4) %% 2)*4 +
  ((i %/ 8) %% 2)*2 + ((i %/ 16) %% 2).
op leaf_exp (k:int) : int =
  nth 0 [1;7;13;5;11;17] (k %/ 32) + 18*reverse5 (k %% 32).
op leaf_point (k:int) : int = 22^(leaf_exp k) %% 3457.
op initial_root : int = 2735.
op initial_other_root : int = 1-initial_root.
op ternary_roots : int list = [1886; 1937; 3091; 2333; 257; 867].
op ternary_root (b:int) : int = nth 0 ternary_roots b.
op binary_roots_64 : int list = [2775; 1510; 2192; 2424; 2571; 147].
op binary_root_64 (b:int) : int = nth 0 binary_roots_64 b.
op binary_roots_32 : int list = [1742; 813; 109; 2339; 624; 704; 1262; 1867; 1611; 222; 1484; 256].
op binary_root_32 (b:int) : int = nth 0 binary_roots_32 b.
op binary_roots_16 : int list = [2637; 3241; 3336; 2700; 3109; 937; 893; 387; 2854; 1713; 2352; 1058; 2663; 2118; 3011; 1181; 2260; 511; 2863; 2255; 3320; 200; 3441; 957].
op binary_root_16 (b:int) : int = nth 0 binary_roots_16 b.
op binary_roots_8 : int list = [484; 3028; 864; 177; 874; 11; 2903; 1591; 470; 2569; 1039; 729; 963; 2682; 62; 1045; 3342; 1909; 3166; 2065; 978; 2433; 1603; 2429; 3077; 2851; 1293; 661; 1428; 1877; 2892; 2465; 2888; 1840; 1927; 1199; 901; 1637; 837; 2008; 176; 3301; 1257; 1950; 2832; 4; 2627; 3407].
op binary_root_8 (b:int) : int = nth 0 binary_roots_8 b.
op binary_roots_4 : int list = [22; 1709; 3182; 1108; 354; 1729; 2489; 858; 1221; 3239; 294; 2725; 2362; 892; 1588; 2678; 1022; 2394; 1053; 1188; 417; 2066; 3430; 1831; 1409; 1501; 1401; 251; 673; 582; 230; 3096; 1907; 1531; 2090; 3333; 1458; 1379; 2517; 1776; 400; 274; 1914; 32; 1408; 2209; 3142; 1772; 2702; 2162; 795; 631; 108; 3047; 2107; 1668; 1310; 2453; 910; 2179; 2537; 1444; 1129; 2692; 2011; 496; 790; 714; 303; 3267; 1398; 2375; 2715; 3329; 2361; 1600; 1260; 3283; 1535; 2175; 2281; 2928; 872; 1427; 562; 3116; 3346; 2534; 415; 25; 3455; 1416; 78; 88; 2482; 2357].
op binary_root_4 (b:int) : int = nth 0 binary_roots_4 b.

lemma integer_power_step (x n:int) : 0<n => x^n=x*x^(n-1).
proof. smt(exprS). qed.
hint simplify expr0@1.
hint simplify integer_power_step@1.

lemma root_order_certificate :
  22^576 %% 3457=1 /\ 22^288 %% 3457<>1 /\ 22^192 %% 3457<>1.
proof. by simplify. qed.
lemma initial_montgomery_certificate :
  (-1033*2775) %% 3457=initial_root /\
  initial_other_root %% 3457=723 /\
  (initial_root^2-initial_root+1) %% 3457=0.
proof. by rewrite /initial_root /initial_other_root; simplify. qed.
lemma ternary_montgomery_certificate :
  map (fun z => (z*2775) %% 3457) [-682; -248; -708; 682] =
    [22^32 %% 3457; 22^64 %% 3457; 22^160 %% 3457; 22^320 %% 3457] /\
  (-886*2775) %% 3457=22^192 %% 3457 /\
  ((22^192 %% 3457)^2+(22^192 %% 3457)+1) %% 3457=0.
proof. by simplify. qed.

lemma binary_montgomery_64 :
  map (fun z => (z*2775) %% 3457) [1; (-722); (-723); (-257); (-1124); (-867)] = binary_roots_64.
proof. by rewrite /binary_roots_64 /=. qed.
lemma binary_length_64 : size binary_roots_64 = 6.
proof. by rewrite /binary_roots_64 /=. qed.

lemma binary_montgomery_32 :
  map (fun z => (z*2775) %% 3457) [(-256); 1484; 1262; (-1590); 1611; 222; 1164; (-1346); 1716; (-1521); (-357); 395] = binary_roots_32.
proof. by rewrite /binary_roots_32 /=. qed.
lemma binary_length_32 : size binary_roots_32 = 12.
proof. by rewrite /binary_roots_32 /=. qed.

lemma binary_montgomery_16 :
  map (fun z => (z*2775) %% 3457) [(-455); 639; 502; 655; (-699); 541; 95; (-1577); (-1241); 550; (-44); 39; (-820); (-216); (-121); (-757); (-348); 937; 893; 387; (-603); 1713; (-1105); 1058] = binary_roots_16.
proof. by rewrite /binary_roots_16 /=. qed.
lemma binary_length_16 : size binary_roots_16 = 24.
proof. by rewrite /binary_roots_16 /=. qed.

lemma binary_montgomery_8 :
  map (fun z => (z*2775) %% 3457) [1449; 837; 901; 1637; (-569); (-1617); (-1530); 1199; 50; (-830); (-625); 4; 176; (-156); 1257; (-1507); (-380); (-606); 1293; 661; 1428; (-1580); (-565); (-992); 548; (-800); 64; (-371); 961; 641; 87; 630; 675; (-834); 205; 54; (-1081); 1351; 1413; (-1331); (-1673); (-1267); (-1558); 281; (-1464); (-588); 1015; 436] = binary_roots_8.
proof. by rewrite /binary_roots_8 /=. qed.
lemma binary_length_8 : size binary_roots_8 = 48.
proof. by rewrite /binary_roots_8 /=. qed.

lemma binary_montgomery_4 :
  map (fun z => (z*2775) %% 3457) [223; 1138; (-1059); (-397); (-183); 1655; 559; (-1674); 277; 933; 1723; 437; (-1514); 242; 1640; 432; (-1583); 696; 774; 1671; 927; 514; 512; 489; 297; 601; 1473; 1130; 1322; 871; 760; 1212; (-312); (-352); 443; 943; 8; 1250; (-100); 1660; (-31); 1206; (-1341); (-1247); 444; 235; 1364; (-1209); 361; 230; 673; 582; 1409; 1501; 1401; 251; 1022; (-1063); 1053; 1188; 417; (-1391); (-27); (-1626); 1685; (-315); 1408; (-1248); 400; 274; (-1543); 32; (-1550); 1531; (-1367); (-124); 1458; 1379; (-940); (-1681); 22; 1709; (-275); 1108; 354; (-1728); (-968); 858; 1221; (-218); 294; (-732); (-1095); 892; 1588; (-779)] = binary_roots_4.
proof. by rewrite /binary_roots_4 /=. qed.
lemma binary_length_4 : size binary_roots_4 = 96.
proof. by rewrite /binary_roots_4 /=. qed.

lemma leaf_point_value_0 : leaf_point 0 = 22.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_1 : leaf_point 1 = 3435.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_2 : leaf_point 2 = 1709.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_3 : leaf_point 3 = 1748.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_4 : leaf_point 4 = 3182.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_5 : leaf_point 5 = 275.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_6 : leaf_point 6 = 1108.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_7 : leaf_point 7 = 2349.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_8 : leaf_point 8 = 354.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_9 : leaf_point 9 = 3103.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_10 : leaf_point 10 = 1729.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_11 : leaf_point 11 = 1728.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_12 : leaf_point 12 = 2489.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_13 : leaf_point 13 = 968.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_14 : leaf_point 14 = 858.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_15 : leaf_point 15 = 2599.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_16 : leaf_point 16 = 1221.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_17 : leaf_point 17 = 2236.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_18 : leaf_point 18 = 3239.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_19 : leaf_point 19 = 218.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_20 : leaf_point 20 = 294.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_21 : leaf_point 21 = 3163.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_22 : leaf_point 22 = 2725.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_23 : leaf_point 23 = 732.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_24 : leaf_point 24 = 2362.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_25 : leaf_point 25 = 1095.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_26 : leaf_point 26 = 892.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_27 : leaf_point 27 = 2565.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_28 : leaf_point 28 = 1588.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_29 : leaf_point 29 = 1869.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_30 : leaf_point 30 = 2678.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_31 : leaf_point 31 = 779.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_32 : leaf_point 32 = 1022.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_33 : leaf_point 33 = 2435.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_34 : leaf_point 34 = 2394.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_35 : leaf_point 35 = 1063.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_36 : leaf_point 36 = 1053.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_37 : leaf_point 37 = 2404.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_38 : leaf_point 38 = 1188.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_39 : leaf_point 39 = 2269.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_40 : leaf_point 40 = 417.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_41 : leaf_point 41 = 3040.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_42 : leaf_point 42 = 2066.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_43 : leaf_point 43 = 1391.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_44 : leaf_point 44 = 3430.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_45 : leaf_point 45 = 27.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_46 : leaf_point 46 = 1831.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_47 : leaf_point 47 = 1626.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_48 : leaf_point 48 = 1409.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_49 : leaf_point 49 = 2048.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_50 : leaf_point 50 = 1501.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_51 : leaf_point 51 = 1956.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_52 : leaf_point 52 = 1401.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_53 : leaf_point 53 = 2056.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_54 : leaf_point 54 = 251.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_55 : leaf_point 55 = 3206.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_56 : leaf_point 56 = 673.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_57 : leaf_point 57 = 2784.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_58 : leaf_point 58 = 582.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_59 : leaf_point 59 = 2875.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_60 : leaf_point 60 = 230.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_61 : leaf_point 61 = 3227.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_62 : leaf_point 62 = 3096.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_63 : leaf_point 63 = 361.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_64 : leaf_point 64 = 1907.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_65 : leaf_point 65 = 1550.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_66 : leaf_point 66 = 1531.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_67 : leaf_point 67 = 1926.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_68 : leaf_point 68 = 2090.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_69 : leaf_point 69 = 1367.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_70 : leaf_point 70 = 3333.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_71 : leaf_point 71 = 124.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_72 : leaf_point 72 = 1458.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_73 : leaf_point 73 = 1999.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_74 : leaf_point 74 = 1379.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_75 : leaf_point 75 = 2078.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_76 : leaf_point 76 = 2517.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_77 : leaf_point 77 = 940.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_78 : leaf_point 78 = 1776.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_79 : leaf_point 79 = 1681.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_80 : leaf_point 80 = 400.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_81 : leaf_point 81 = 3057.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_82 : leaf_point 82 = 274.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_83 : leaf_point 83 = 3183.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_84 : leaf_point 84 = 1914.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_85 : leaf_point 85 = 1543.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_86 : leaf_point 86 = 32.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_87 : leaf_point 87 = 3425.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_88 : leaf_point 88 = 1408.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_89 : leaf_point 89 = 2049.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_90 : leaf_point 90 = 2209.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_91 : leaf_point 91 = 1248.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_92 : leaf_point 92 = 3142.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_93 : leaf_point 93 = 315.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_94 : leaf_point 94 = 1772.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_95 : leaf_point 95 = 1685.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_96 : leaf_point 96 = 2702.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_97 : leaf_point 97 = 755.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_98 : leaf_point 98 = 2162.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_99 : leaf_point 99 = 1295.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_100 : leaf_point 100 = 795.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_101 : leaf_point 101 = 2662.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_102 : leaf_point 102 = 631.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_103 : leaf_point 103 = 2826.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_104 : leaf_point 104 = 108.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_105 : leaf_point 105 = 3349.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_106 : leaf_point 106 = 3047.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_107 : leaf_point 107 = 410.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_108 : leaf_point 108 = 2107.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_109 : leaf_point 109 = 1350.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_110 : leaf_point 110 = 1668.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_111 : leaf_point 111 = 1789.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_112 : leaf_point 112 = 1310.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_113 : leaf_point 113 = 2147.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_114 : leaf_point 114 = 2453.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_115 : leaf_point 115 = 1004.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_116 : leaf_point 116 = 910.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_117 : leaf_point 117 = 2547.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_118 : leaf_point 118 = 2179.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_119 : leaf_point 119 = 1278.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_120 : leaf_point 120 = 2537.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_121 : leaf_point 121 = 920.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_122 : leaf_point 122 = 1444.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_123 : leaf_point 123 = 2013.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_124 : leaf_point 124 = 1129.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_125 : leaf_point 125 = 2328.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_126 : leaf_point 126 = 2692.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_127 : leaf_point 127 = 765.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_128 : leaf_point 128 = 2011.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_129 : leaf_point 129 = 1446.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_130 : leaf_point 130 = 496.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_131 : leaf_point 131 = 2961.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_132 : leaf_point 132 = 790.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_133 : leaf_point 133 = 2667.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_134 : leaf_point 134 = 714.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_135 : leaf_point 135 = 2743.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_136 : leaf_point 136 = 303.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_137 : leaf_point 137 = 3154.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_138 : leaf_point 138 = 3267.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_139 : leaf_point 139 = 190.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_140 : leaf_point 140 = 1398.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_141 : leaf_point 141 = 2059.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_142 : leaf_point 142 = 2375.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_143 : leaf_point 143 = 1082.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_144 : leaf_point 144 = 2715.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_145 : leaf_point 145 = 742.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_146 : leaf_point 146 = 3329.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_147 : leaf_point 147 = 128.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_148 : leaf_point 148 = 2361.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_149 : leaf_point 149 = 1096.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_150 : leaf_point 150 = 1600.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_151 : leaf_point 151 = 1857.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_152 : leaf_point 152 = 1260.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_153 : leaf_point 153 = 2197.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_154 : leaf_point 154 = 3283.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_155 : leaf_point 155 = 174.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_156 : leaf_point 156 = 1535.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_157 : leaf_point 157 = 1922.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_158 : leaf_point 158 = 2175.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_159 : leaf_point 159 = 1282.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_160 : leaf_point 160 = 2281.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_161 : leaf_point 161 = 1176.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_162 : leaf_point 162 = 2928.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_163 : leaf_point 163 = 529.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_164 : leaf_point 164 = 872.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_165 : leaf_point 165 = 2585.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_166 : leaf_point 166 = 1427.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_167 : leaf_point 167 = 2030.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_168 : leaf_point 168 = 562.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_169 : leaf_point 169 = 2895.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_170 : leaf_point 170 = 3116.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_171 : leaf_point 171 = 341.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_172 : leaf_point 172 = 3346.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_173 : leaf_point 173 = 111.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_174 : leaf_point 174 = 2534.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_175 : leaf_point 175 = 923.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_176 : leaf_point 176 = 415.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_177 : leaf_point 177 = 3042.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_178 : leaf_point 178 = 25.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_179 : leaf_point 179 = 3432.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_180 : leaf_point 180 = 3455.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_181 : leaf_point 181 = 2.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_182 : leaf_point 182 = 1416.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_183 : leaf_point 183 = 2041.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_184 : leaf_point 184 = 78.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_185 : leaf_point 185 = 3379.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_186 : leaf_point 186 = 88.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_187 : leaf_point 187 = 3369.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_188 : leaf_point 188 = 2482.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_189 : leaf_point 189 = 975.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_190 : leaf_point 190 = 2357.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_value_191 : leaf_point 191 = 1100.
proof. rewrite /leaf_point /leaf_exp /reverse5; by simplify. qed.

lemma leaf_point_is_root (k:int) : 0<=k<192 =>
  (leaf_point k^192-leaf_point k^96+1) %% 3457=0.
proof.
move=> Hk.
case (k = 0) => E0.
+ by rewrite E0 leaf_point_value_0; simplify.
case (k = 1) => E1.
+ by rewrite E1 leaf_point_value_1; simplify.
case (k = 2) => E2.
+ by rewrite E2 leaf_point_value_2; simplify.
case (k = 3) => E3.
+ by rewrite E3 leaf_point_value_3; simplify.
case (k = 4) => E4.
+ by rewrite E4 leaf_point_value_4; simplify.
case (k = 5) => E5.
+ by rewrite E5 leaf_point_value_5; simplify.
case (k = 6) => E6.
+ by rewrite E6 leaf_point_value_6; simplify.
case (k = 7) => E7.
+ by rewrite E7 leaf_point_value_7; simplify.
case (k = 8) => E8.
+ by rewrite E8 leaf_point_value_8; simplify.
case (k = 9) => E9.
+ by rewrite E9 leaf_point_value_9; simplify.
case (k = 10) => E10.
+ by rewrite E10 leaf_point_value_10; simplify.
case (k = 11) => E11.
+ by rewrite E11 leaf_point_value_11; simplify.
case (k = 12) => E12.
+ by rewrite E12 leaf_point_value_12; simplify.
case (k = 13) => E13.
+ by rewrite E13 leaf_point_value_13; simplify.
case (k = 14) => E14.
+ by rewrite E14 leaf_point_value_14; simplify.
case (k = 15) => E15.
+ by rewrite E15 leaf_point_value_15; simplify.
case (k = 16) => E16.
+ by rewrite E16 leaf_point_value_16; simplify.
case (k = 17) => E17.
+ by rewrite E17 leaf_point_value_17; simplify.
case (k = 18) => E18.
+ by rewrite E18 leaf_point_value_18; simplify.
case (k = 19) => E19.
+ by rewrite E19 leaf_point_value_19; simplify.
case (k = 20) => E20.
+ by rewrite E20 leaf_point_value_20; simplify.
case (k = 21) => E21.
+ by rewrite E21 leaf_point_value_21; simplify.
case (k = 22) => E22.
+ by rewrite E22 leaf_point_value_22; simplify.
case (k = 23) => E23.
+ by rewrite E23 leaf_point_value_23; simplify.
case (k = 24) => E24.
+ by rewrite E24 leaf_point_value_24; simplify.
case (k = 25) => E25.
+ by rewrite E25 leaf_point_value_25; simplify.
case (k = 26) => E26.
+ by rewrite E26 leaf_point_value_26; simplify.
case (k = 27) => E27.
+ by rewrite E27 leaf_point_value_27; simplify.
case (k = 28) => E28.
+ by rewrite E28 leaf_point_value_28; simplify.
case (k = 29) => E29.
+ by rewrite E29 leaf_point_value_29; simplify.
case (k = 30) => E30.
+ by rewrite E30 leaf_point_value_30; simplify.
case (k = 31) => E31.
+ by rewrite E31 leaf_point_value_31; simplify.
case (k = 32) => E32.
+ by rewrite E32 leaf_point_value_32; simplify.
case (k = 33) => E33.
+ by rewrite E33 leaf_point_value_33; simplify.
case (k = 34) => E34.
+ by rewrite E34 leaf_point_value_34; simplify.
case (k = 35) => E35.
+ by rewrite E35 leaf_point_value_35; simplify.
case (k = 36) => E36.
+ by rewrite E36 leaf_point_value_36; simplify.
case (k = 37) => E37.
+ by rewrite E37 leaf_point_value_37; simplify.
case (k = 38) => E38.
+ by rewrite E38 leaf_point_value_38; simplify.
case (k = 39) => E39.
+ by rewrite E39 leaf_point_value_39; simplify.
case (k = 40) => E40.
+ by rewrite E40 leaf_point_value_40; simplify.
case (k = 41) => E41.
+ by rewrite E41 leaf_point_value_41; simplify.
case (k = 42) => E42.
+ by rewrite E42 leaf_point_value_42; simplify.
case (k = 43) => E43.
+ by rewrite E43 leaf_point_value_43; simplify.
case (k = 44) => E44.
+ by rewrite E44 leaf_point_value_44; simplify.
case (k = 45) => E45.
+ by rewrite E45 leaf_point_value_45; simplify.
case (k = 46) => E46.
+ by rewrite E46 leaf_point_value_46; simplify.
case (k = 47) => E47.
+ by rewrite E47 leaf_point_value_47; simplify.
case (k = 48) => E48.
+ by rewrite E48 leaf_point_value_48; simplify.
case (k = 49) => E49.
+ by rewrite E49 leaf_point_value_49; simplify.
case (k = 50) => E50.
+ by rewrite E50 leaf_point_value_50; simplify.
case (k = 51) => E51.
+ by rewrite E51 leaf_point_value_51; simplify.
case (k = 52) => E52.
+ by rewrite E52 leaf_point_value_52; simplify.
case (k = 53) => E53.
+ by rewrite E53 leaf_point_value_53; simplify.
case (k = 54) => E54.
+ by rewrite E54 leaf_point_value_54; simplify.
case (k = 55) => E55.
+ by rewrite E55 leaf_point_value_55; simplify.
case (k = 56) => E56.
+ by rewrite E56 leaf_point_value_56; simplify.
case (k = 57) => E57.
+ by rewrite E57 leaf_point_value_57; simplify.
case (k = 58) => E58.
+ by rewrite E58 leaf_point_value_58; simplify.
case (k = 59) => E59.
+ by rewrite E59 leaf_point_value_59; simplify.
case (k = 60) => E60.
+ by rewrite E60 leaf_point_value_60; simplify.
case (k = 61) => E61.
+ by rewrite E61 leaf_point_value_61; simplify.
case (k = 62) => E62.
+ by rewrite E62 leaf_point_value_62; simplify.
case (k = 63) => E63.
+ by rewrite E63 leaf_point_value_63; simplify.
case (k = 64) => E64.
+ by rewrite E64 leaf_point_value_64; simplify.
case (k = 65) => E65.
+ by rewrite E65 leaf_point_value_65; simplify.
case (k = 66) => E66.
+ by rewrite E66 leaf_point_value_66; simplify.
case (k = 67) => E67.
+ by rewrite E67 leaf_point_value_67; simplify.
case (k = 68) => E68.
+ by rewrite E68 leaf_point_value_68; simplify.
case (k = 69) => E69.
+ by rewrite E69 leaf_point_value_69; simplify.
case (k = 70) => E70.
+ by rewrite E70 leaf_point_value_70; simplify.
case (k = 71) => E71.
+ by rewrite E71 leaf_point_value_71; simplify.
case (k = 72) => E72.
+ by rewrite E72 leaf_point_value_72; simplify.
case (k = 73) => E73.
+ by rewrite E73 leaf_point_value_73; simplify.
case (k = 74) => E74.
+ by rewrite E74 leaf_point_value_74; simplify.
case (k = 75) => E75.
+ by rewrite E75 leaf_point_value_75; simplify.
case (k = 76) => E76.
+ by rewrite E76 leaf_point_value_76; simplify.
case (k = 77) => E77.
+ by rewrite E77 leaf_point_value_77; simplify.
case (k = 78) => E78.
+ by rewrite E78 leaf_point_value_78; simplify.
case (k = 79) => E79.
+ by rewrite E79 leaf_point_value_79; simplify.
case (k = 80) => E80.
+ by rewrite E80 leaf_point_value_80; simplify.
case (k = 81) => E81.
+ by rewrite E81 leaf_point_value_81; simplify.
case (k = 82) => E82.
+ by rewrite E82 leaf_point_value_82; simplify.
case (k = 83) => E83.
+ by rewrite E83 leaf_point_value_83; simplify.
case (k = 84) => E84.
+ by rewrite E84 leaf_point_value_84; simplify.
case (k = 85) => E85.
+ by rewrite E85 leaf_point_value_85; simplify.
case (k = 86) => E86.
+ by rewrite E86 leaf_point_value_86; simplify.
case (k = 87) => E87.
+ by rewrite E87 leaf_point_value_87; simplify.
case (k = 88) => E88.
+ by rewrite E88 leaf_point_value_88; simplify.
case (k = 89) => E89.
+ by rewrite E89 leaf_point_value_89; simplify.
case (k = 90) => E90.
+ by rewrite E90 leaf_point_value_90; simplify.
case (k = 91) => E91.
+ by rewrite E91 leaf_point_value_91; simplify.
case (k = 92) => E92.
+ by rewrite E92 leaf_point_value_92; simplify.
case (k = 93) => E93.
+ by rewrite E93 leaf_point_value_93; simplify.
case (k = 94) => E94.
+ by rewrite E94 leaf_point_value_94; simplify.
case (k = 95) => E95.
+ by rewrite E95 leaf_point_value_95; simplify.
case (k = 96) => E96.
+ by rewrite E96 leaf_point_value_96; simplify.
case (k = 97) => E97.
+ by rewrite E97 leaf_point_value_97; simplify.
case (k = 98) => E98.
+ by rewrite E98 leaf_point_value_98; simplify.
case (k = 99) => E99.
+ by rewrite E99 leaf_point_value_99; simplify.
case (k = 100) => E100.
+ by rewrite E100 leaf_point_value_100; simplify.
case (k = 101) => E101.
+ by rewrite E101 leaf_point_value_101; simplify.
case (k = 102) => E102.
+ by rewrite E102 leaf_point_value_102; simplify.
case (k = 103) => E103.
+ by rewrite E103 leaf_point_value_103; simplify.
case (k = 104) => E104.
+ by rewrite E104 leaf_point_value_104; simplify.
case (k = 105) => E105.
+ by rewrite E105 leaf_point_value_105; simplify.
case (k = 106) => E106.
+ by rewrite E106 leaf_point_value_106; simplify.
case (k = 107) => E107.
+ by rewrite E107 leaf_point_value_107; simplify.
case (k = 108) => E108.
+ by rewrite E108 leaf_point_value_108; simplify.
case (k = 109) => E109.
+ by rewrite E109 leaf_point_value_109; simplify.
case (k = 110) => E110.
+ by rewrite E110 leaf_point_value_110; simplify.
case (k = 111) => E111.
+ by rewrite E111 leaf_point_value_111; simplify.
case (k = 112) => E112.
+ by rewrite E112 leaf_point_value_112; simplify.
case (k = 113) => E113.
+ by rewrite E113 leaf_point_value_113; simplify.
case (k = 114) => E114.
+ by rewrite E114 leaf_point_value_114; simplify.
case (k = 115) => E115.
+ by rewrite E115 leaf_point_value_115; simplify.
case (k = 116) => E116.
+ by rewrite E116 leaf_point_value_116; simplify.
case (k = 117) => E117.
+ by rewrite E117 leaf_point_value_117; simplify.
case (k = 118) => E118.
+ by rewrite E118 leaf_point_value_118; simplify.
case (k = 119) => E119.
+ by rewrite E119 leaf_point_value_119; simplify.
case (k = 120) => E120.
+ by rewrite E120 leaf_point_value_120; simplify.
case (k = 121) => E121.
+ by rewrite E121 leaf_point_value_121; simplify.
case (k = 122) => E122.
+ by rewrite E122 leaf_point_value_122; simplify.
case (k = 123) => E123.
+ by rewrite E123 leaf_point_value_123; simplify.
case (k = 124) => E124.
+ by rewrite E124 leaf_point_value_124; simplify.
case (k = 125) => E125.
+ by rewrite E125 leaf_point_value_125; simplify.
case (k = 126) => E126.
+ by rewrite E126 leaf_point_value_126; simplify.
case (k = 127) => E127.
+ by rewrite E127 leaf_point_value_127; simplify.
case (k = 128) => E128.
+ by rewrite E128 leaf_point_value_128; simplify.
case (k = 129) => E129.
+ by rewrite E129 leaf_point_value_129; simplify.
case (k = 130) => E130.
+ by rewrite E130 leaf_point_value_130; simplify.
case (k = 131) => E131.
+ by rewrite E131 leaf_point_value_131; simplify.
case (k = 132) => E132.
+ by rewrite E132 leaf_point_value_132; simplify.
case (k = 133) => E133.
+ by rewrite E133 leaf_point_value_133; simplify.
case (k = 134) => E134.
+ by rewrite E134 leaf_point_value_134; simplify.
case (k = 135) => E135.
+ by rewrite E135 leaf_point_value_135; simplify.
case (k = 136) => E136.
+ by rewrite E136 leaf_point_value_136; simplify.
case (k = 137) => E137.
+ by rewrite E137 leaf_point_value_137; simplify.
case (k = 138) => E138.
+ by rewrite E138 leaf_point_value_138; simplify.
case (k = 139) => E139.
+ by rewrite E139 leaf_point_value_139; simplify.
case (k = 140) => E140.
+ by rewrite E140 leaf_point_value_140; simplify.
case (k = 141) => E141.
+ by rewrite E141 leaf_point_value_141; simplify.
case (k = 142) => E142.
+ by rewrite E142 leaf_point_value_142; simplify.
case (k = 143) => E143.
+ by rewrite E143 leaf_point_value_143; simplify.
case (k = 144) => E144.
+ by rewrite E144 leaf_point_value_144; simplify.
case (k = 145) => E145.
+ by rewrite E145 leaf_point_value_145; simplify.
case (k = 146) => E146.
+ by rewrite E146 leaf_point_value_146; simplify.
case (k = 147) => E147.
+ by rewrite E147 leaf_point_value_147; simplify.
case (k = 148) => E148.
+ by rewrite E148 leaf_point_value_148; simplify.
case (k = 149) => E149.
+ by rewrite E149 leaf_point_value_149; simplify.
case (k = 150) => E150.
+ by rewrite E150 leaf_point_value_150; simplify.
case (k = 151) => E151.
+ by rewrite E151 leaf_point_value_151; simplify.
case (k = 152) => E152.
+ by rewrite E152 leaf_point_value_152; simplify.
case (k = 153) => E153.
+ by rewrite E153 leaf_point_value_153; simplify.
case (k = 154) => E154.
+ by rewrite E154 leaf_point_value_154; simplify.
case (k = 155) => E155.
+ by rewrite E155 leaf_point_value_155; simplify.
case (k = 156) => E156.
+ by rewrite E156 leaf_point_value_156; simplify.
case (k = 157) => E157.
+ by rewrite E157 leaf_point_value_157; simplify.
case (k = 158) => E158.
+ by rewrite E158 leaf_point_value_158; simplify.
case (k = 159) => E159.
+ by rewrite E159 leaf_point_value_159; simplify.
case (k = 160) => E160.
+ by rewrite E160 leaf_point_value_160; simplify.
case (k = 161) => E161.
+ by rewrite E161 leaf_point_value_161; simplify.
case (k = 162) => E162.
+ by rewrite E162 leaf_point_value_162; simplify.
case (k = 163) => E163.
+ by rewrite E163 leaf_point_value_163; simplify.
case (k = 164) => E164.
+ by rewrite E164 leaf_point_value_164; simplify.
case (k = 165) => E165.
+ by rewrite E165 leaf_point_value_165; simplify.
case (k = 166) => E166.
+ by rewrite E166 leaf_point_value_166; simplify.
case (k = 167) => E167.
+ by rewrite E167 leaf_point_value_167; simplify.
case (k = 168) => E168.
+ by rewrite E168 leaf_point_value_168; simplify.
case (k = 169) => E169.
+ by rewrite E169 leaf_point_value_169; simplify.
case (k = 170) => E170.
+ by rewrite E170 leaf_point_value_170; simplify.
case (k = 171) => E171.
+ by rewrite E171 leaf_point_value_171; simplify.
case (k = 172) => E172.
+ by rewrite E172 leaf_point_value_172; simplify.
case (k = 173) => E173.
+ by rewrite E173 leaf_point_value_173; simplify.
case (k = 174) => E174.
+ by rewrite E174 leaf_point_value_174; simplify.
case (k = 175) => E175.
+ by rewrite E175 leaf_point_value_175; simplify.
case (k = 176) => E176.
+ by rewrite E176 leaf_point_value_176; simplify.
case (k = 177) => E177.
+ by rewrite E177 leaf_point_value_177; simplify.
case (k = 178) => E178.
+ by rewrite E178 leaf_point_value_178; simplify.
case (k = 179) => E179.
+ by rewrite E179 leaf_point_value_179; simplify.
case (k = 180) => E180.
+ by rewrite E180 leaf_point_value_180; simplify.
case (k = 181) => E181.
+ by rewrite E181 leaf_point_value_181; simplify.
case (k = 182) => E182.
+ by rewrite E182 leaf_point_value_182; simplify.
case (k = 183) => E183.
+ by rewrite E183 leaf_point_value_183; simplify.
case (k = 184) => E184.
+ by rewrite E184 leaf_point_value_184; simplify.
case (k = 185) => E185.
+ by rewrite E185 leaf_point_value_185; simplify.
case (k = 186) => E186.
+ by rewrite E186 leaf_point_value_186; simplify.
case (k = 187) => E187.
+ by rewrite E187 leaf_point_value_187; simplify.
case (k = 188) => E188.
+ by rewrite E188 leaf_point_value_188; simplify.
case (k = 189) => E189.
+ by rewrite E189 leaf_point_value_189; simplify.
case (k = 190) => E190.
+ by rewrite E190 leaf_point_value_190; simplify.
have -> : k = 191 by smt().
by rewrite leaf_point_value_191; simplify.
qed.
