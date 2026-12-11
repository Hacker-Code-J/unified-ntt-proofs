(* Generated independent mathematical evaluation points. *)
require import AllCore IntDiv Ring MLKEMFullView.

op residue_point (k:int) : int =
  17^(2*reverse7 k+1) %% 3329.

lemma residue_point_value_0 :
  residue_point 0 = 17.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_1 :
  residue_point 1 = 3312.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_2 :
  residue_point 2 = 2761.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_3 :
  residue_point 3 = 568.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_4 :
  residue_point 4 = 583.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_5 :
  residue_point 5 = 2746.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_6 :
  residue_point 6 = 2649.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_7 :
  residue_point 7 = 680.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_8 :
  residue_point 8 = 1637.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_9 :
  residue_point 9 = 1692.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_10 :
  residue_point 10 = 723.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_11 :
  residue_point 11 = 2606.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_12 :
  residue_point 12 = 2288.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_13 :
  residue_point 13 = 1041.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_14 :
  residue_point 14 = 1100.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_15 :
  residue_point 15 = 2229.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_16 :
  residue_point 16 = 1409.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_17 :
  residue_point 17 = 1920.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_18 :
  residue_point 18 = 2662.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_19 :
  residue_point 19 = 667.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_20 :
  residue_point 20 = 3281.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_21 :
  residue_point 21 = 48.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_22 :
  residue_point 22 = 233.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_23 :
  residue_point 23 = 3096.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_24 :
  residue_point 24 = 756.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_25 :
  residue_point 25 = 2573.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_26 :
  residue_point 26 = 2156.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_27 :
  residue_point 27 = 1173.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_28 :
  residue_point 28 = 3015.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_29 :
  residue_point 29 = 314.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_30 :
  residue_point 30 = 3050.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_31 :
  residue_point 31 = 279.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_32 :
  residue_point 32 = 1703.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_33 :
  residue_point 33 = 1626.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_34 :
  residue_point 34 = 1651.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_35 :
  residue_point 35 = 1678.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_36 :
  residue_point 36 = 2789.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_37 :
  residue_point 37 = 540.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_38 :
  residue_point 38 = 1789.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_39 :
  residue_point 39 = 1540.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_40 :
  residue_point 40 = 1847.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_41 :
  residue_point 41 = 1482.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_42 :
  residue_point 42 = 952.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_43 :
  residue_point 43 = 2377.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_44 :
  residue_point 44 = 1461.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_45 :
  residue_point 45 = 1868.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_46 :
  residue_point 46 = 2687.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_47 :
  residue_point 47 = 642.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_48 :
  residue_point 48 = 939.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_49 :
  residue_point 49 = 2390.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_50 :
  residue_point 50 = 2308.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_51 :
  residue_point 51 = 1021.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_52 :
  residue_point 52 = 2437.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_53 :
  residue_point 53 = 892.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_54 :
  residue_point 54 = 2388.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_55 :
  residue_point 55 = 941.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_56 :
  residue_point 56 = 733.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_57 :
  residue_point 57 = 2596.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_58 :
  residue_point 58 = 2337.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_59 :
  residue_point 59 = 992.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_60 :
  residue_point 60 = 268.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_61 :
  residue_point 61 = 3061.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_62 :
  residue_point 62 = 641.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_63 :
  residue_point 63 = 2688.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_64 :
  residue_point 64 = 1584.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_65 :
  residue_point 65 = 1745.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_66 :
  residue_point 66 = 2298.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_67 :
  residue_point 67 = 1031.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_68 :
  residue_point 68 = 2037.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_69 :
  residue_point 69 = 1292.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_70 :
  residue_point 70 = 3220.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_71 :
  residue_point 71 = 109.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_72 :
  residue_point 72 = 375.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_73 :
  residue_point 73 = 2954.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_74 :
  residue_point 74 = 2549.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_75 :
  residue_point 75 = 780.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_76 :
  residue_point 76 = 2090.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_77 :
  residue_point 77 = 1239.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_78 :
  residue_point 78 = 1645.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_79 :
  residue_point 79 = 1684.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_80 :
  residue_point 80 = 1063.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_81 :
  residue_point 81 = 2266.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_82 :
  residue_point 82 = 319.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_83 :
  residue_point 83 = 3010.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_84 :
  residue_point 84 = 2773.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_85 :
  residue_point 85 = 556.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_86 :
  residue_point 86 = 757.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_87 :
  residue_point 87 = 2572.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_88 :
  residue_point 88 = 2099.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_89 :
  residue_point 89 = 1230.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_90 :
  residue_point 90 = 561.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_91 :
  residue_point 91 = 2768.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_92 :
  residue_point 92 = 2466.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_93 :
  residue_point 93 = 863.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_94 :
  residue_point 94 = 2594.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_95 :
  residue_point 95 = 735.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_96 :
  residue_point 96 = 2804.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_97 :
  residue_point 97 = 525.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_98 :
  residue_point 98 = 1092.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_99 :
  residue_point 99 = 2237.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_100 :
  residue_point 100 = 403.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_101 :
  residue_point 101 = 2926.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_102 :
  residue_point 102 = 1026.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_103 :
  residue_point 103 = 2303.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_104 :
  residue_point 104 = 1143.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_105 :
  residue_point 105 = 2186.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_106 :
  residue_point 106 = 2150.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_107 :
  residue_point 107 = 1179.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_108 :
  residue_point 108 = 2775.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_109 :
  residue_point 109 = 554.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_110 :
  residue_point 110 = 886.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_111 :
  residue_point 111 = 2443.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_112 :
  residue_point 112 = 1722.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_113 :
  residue_point 113 = 1607.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_114 :
  residue_point 114 = 1212.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_115 :
  residue_point 115 = 2117.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_116 :
  residue_point 116 = 1874.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_117 :
  residue_point 117 = 1455.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_118 :
  residue_point 118 = 1029.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_119 :
  residue_point 119 = 2300.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_120 :
  residue_point 120 = 2110.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_121 :
  residue_point 121 = 1219.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_122 :
  residue_point 122 = 2935.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_123 :
  residue_point 123 = 394.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_124 :
  residue_point 124 = 885.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_125 :
  residue_point 125 = 2444.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_126 :
  residue_point 126 = 2154.
proof. rewrite /residue_point /reverse7; by simplify. qed.
lemma residue_point_value_127 :
  residue_point 127 = 1175.
proof. rewrite /residue_point /reverse7; by simplify. qed.

lemma residue_point_is_root (k:int) :
  0 <= k < 128 => residue_point k ^ 128 %% 3329 = 3328.
proof.
move=> Hk.
case (k = 0) => E0.
+ by rewrite E0 residue_point_value_0; simplify.
case (k = 1) => E1.
+ by rewrite E1 residue_point_value_1; simplify.
case (k = 2) => E2.
+ by rewrite E2 residue_point_value_2; simplify.
case (k = 3) => E3.
+ by rewrite E3 residue_point_value_3; simplify.
case (k = 4) => E4.
+ by rewrite E4 residue_point_value_4; simplify.
case (k = 5) => E5.
+ by rewrite E5 residue_point_value_5; simplify.
case (k = 6) => E6.
+ by rewrite E6 residue_point_value_6; simplify.
case (k = 7) => E7.
+ by rewrite E7 residue_point_value_7; simplify.
case (k = 8) => E8.
+ by rewrite E8 residue_point_value_8; simplify.
case (k = 9) => E9.
+ by rewrite E9 residue_point_value_9; simplify.
case (k = 10) => E10.
+ by rewrite E10 residue_point_value_10; simplify.
case (k = 11) => E11.
+ by rewrite E11 residue_point_value_11; simplify.
case (k = 12) => E12.
+ by rewrite E12 residue_point_value_12; simplify.
case (k = 13) => E13.
+ by rewrite E13 residue_point_value_13; simplify.
case (k = 14) => E14.
+ by rewrite E14 residue_point_value_14; simplify.
case (k = 15) => E15.
+ by rewrite E15 residue_point_value_15; simplify.
case (k = 16) => E16.
+ by rewrite E16 residue_point_value_16; simplify.
case (k = 17) => E17.
+ by rewrite E17 residue_point_value_17; simplify.
case (k = 18) => E18.
+ by rewrite E18 residue_point_value_18; simplify.
case (k = 19) => E19.
+ by rewrite E19 residue_point_value_19; simplify.
case (k = 20) => E20.
+ by rewrite E20 residue_point_value_20; simplify.
case (k = 21) => E21.
+ by rewrite E21 residue_point_value_21; simplify.
case (k = 22) => E22.
+ by rewrite E22 residue_point_value_22; simplify.
case (k = 23) => E23.
+ by rewrite E23 residue_point_value_23; simplify.
case (k = 24) => E24.
+ by rewrite E24 residue_point_value_24; simplify.
case (k = 25) => E25.
+ by rewrite E25 residue_point_value_25; simplify.
case (k = 26) => E26.
+ by rewrite E26 residue_point_value_26; simplify.
case (k = 27) => E27.
+ by rewrite E27 residue_point_value_27; simplify.
case (k = 28) => E28.
+ by rewrite E28 residue_point_value_28; simplify.
case (k = 29) => E29.
+ by rewrite E29 residue_point_value_29; simplify.
case (k = 30) => E30.
+ by rewrite E30 residue_point_value_30; simplify.
case (k = 31) => E31.
+ by rewrite E31 residue_point_value_31; simplify.
case (k = 32) => E32.
+ by rewrite E32 residue_point_value_32; simplify.
case (k = 33) => E33.
+ by rewrite E33 residue_point_value_33; simplify.
case (k = 34) => E34.
+ by rewrite E34 residue_point_value_34; simplify.
case (k = 35) => E35.
+ by rewrite E35 residue_point_value_35; simplify.
case (k = 36) => E36.
+ by rewrite E36 residue_point_value_36; simplify.
case (k = 37) => E37.
+ by rewrite E37 residue_point_value_37; simplify.
case (k = 38) => E38.
+ by rewrite E38 residue_point_value_38; simplify.
case (k = 39) => E39.
+ by rewrite E39 residue_point_value_39; simplify.
case (k = 40) => E40.
+ by rewrite E40 residue_point_value_40; simplify.
case (k = 41) => E41.
+ by rewrite E41 residue_point_value_41; simplify.
case (k = 42) => E42.
+ by rewrite E42 residue_point_value_42; simplify.
case (k = 43) => E43.
+ by rewrite E43 residue_point_value_43; simplify.
case (k = 44) => E44.
+ by rewrite E44 residue_point_value_44; simplify.
case (k = 45) => E45.
+ by rewrite E45 residue_point_value_45; simplify.
case (k = 46) => E46.
+ by rewrite E46 residue_point_value_46; simplify.
case (k = 47) => E47.
+ by rewrite E47 residue_point_value_47; simplify.
case (k = 48) => E48.
+ by rewrite E48 residue_point_value_48; simplify.
case (k = 49) => E49.
+ by rewrite E49 residue_point_value_49; simplify.
case (k = 50) => E50.
+ by rewrite E50 residue_point_value_50; simplify.
case (k = 51) => E51.
+ by rewrite E51 residue_point_value_51; simplify.
case (k = 52) => E52.
+ by rewrite E52 residue_point_value_52; simplify.
case (k = 53) => E53.
+ by rewrite E53 residue_point_value_53; simplify.
case (k = 54) => E54.
+ by rewrite E54 residue_point_value_54; simplify.
case (k = 55) => E55.
+ by rewrite E55 residue_point_value_55; simplify.
case (k = 56) => E56.
+ by rewrite E56 residue_point_value_56; simplify.
case (k = 57) => E57.
+ by rewrite E57 residue_point_value_57; simplify.
case (k = 58) => E58.
+ by rewrite E58 residue_point_value_58; simplify.
case (k = 59) => E59.
+ by rewrite E59 residue_point_value_59; simplify.
case (k = 60) => E60.
+ by rewrite E60 residue_point_value_60; simplify.
case (k = 61) => E61.
+ by rewrite E61 residue_point_value_61; simplify.
case (k = 62) => E62.
+ by rewrite E62 residue_point_value_62; simplify.
case (k = 63) => E63.
+ by rewrite E63 residue_point_value_63; simplify.
case (k = 64) => E64.
+ by rewrite E64 residue_point_value_64; simplify.
case (k = 65) => E65.
+ by rewrite E65 residue_point_value_65; simplify.
case (k = 66) => E66.
+ by rewrite E66 residue_point_value_66; simplify.
case (k = 67) => E67.
+ by rewrite E67 residue_point_value_67; simplify.
case (k = 68) => E68.
+ by rewrite E68 residue_point_value_68; simplify.
case (k = 69) => E69.
+ by rewrite E69 residue_point_value_69; simplify.
case (k = 70) => E70.
+ by rewrite E70 residue_point_value_70; simplify.
case (k = 71) => E71.
+ by rewrite E71 residue_point_value_71; simplify.
case (k = 72) => E72.
+ by rewrite E72 residue_point_value_72; simplify.
case (k = 73) => E73.
+ by rewrite E73 residue_point_value_73; simplify.
case (k = 74) => E74.
+ by rewrite E74 residue_point_value_74; simplify.
case (k = 75) => E75.
+ by rewrite E75 residue_point_value_75; simplify.
case (k = 76) => E76.
+ by rewrite E76 residue_point_value_76; simplify.
case (k = 77) => E77.
+ by rewrite E77 residue_point_value_77; simplify.
case (k = 78) => E78.
+ by rewrite E78 residue_point_value_78; simplify.
case (k = 79) => E79.
+ by rewrite E79 residue_point_value_79; simplify.
case (k = 80) => E80.
+ by rewrite E80 residue_point_value_80; simplify.
case (k = 81) => E81.
+ by rewrite E81 residue_point_value_81; simplify.
case (k = 82) => E82.
+ by rewrite E82 residue_point_value_82; simplify.
case (k = 83) => E83.
+ by rewrite E83 residue_point_value_83; simplify.
case (k = 84) => E84.
+ by rewrite E84 residue_point_value_84; simplify.
case (k = 85) => E85.
+ by rewrite E85 residue_point_value_85; simplify.
case (k = 86) => E86.
+ by rewrite E86 residue_point_value_86; simplify.
case (k = 87) => E87.
+ by rewrite E87 residue_point_value_87; simplify.
case (k = 88) => E88.
+ by rewrite E88 residue_point_value_88; simplify.
case (k = 89) => E89.
+ by rewrite E89 residue_point_value_89; simplify.
case (k = 90) => E90.
+ by rewrite E90 residue_point_value_90; simplify.
case (k = 91) => E91.
+ by rewrite E91 residue_point_value_91; simplify.
case (k = 92) => E92.
+ by rewrite E92 residue_point_value_92; simplify.
case (k = 93) => E93.
+ by rewrite E93 residue_point_value_93; simplify.
case (k = 94) => E94.
+ by rewrite E94 residue_point_value_94; simplify.
case (k = 95) => E95.
+ by rewrite E95 residue_point_value_95; simplify.
case (k = 96) => E96.
+ by rewrite E96 residue_point_value_96; simplify.
case (k = 97) => E97.
+ by rewrite E97 residue_point_value_97; simplify.
case (k = 98) => E98.
+ by rewrite E98 residue_point_value_98; simplify.
case (k = 99) => E99.
+ by rewrite E99 residue_point_value_99; simplify.
case (k = 100) => E100.
+ by rewrite E100 residue_point_value_100; simplify.
case (k = 101) => E101.
+ by rewrite E101 residue_point_value_101; simplify.
case (k = 102) => E102.
+ by rewrite E102 residue_point_value_102; simplify.
case (k = 103) => E103.
+ by rewrite E103 residue_point_value_103; simplify.
case (k = 104) => E104.
+ by rewrite E104 residue_point_value_104; simplify.
case (k = 105) => E105.
+ by rewrite E105 residue_point_value_105; simplify.
case (k = 106) => E106.
+ by rewrite E106 residue_point_value_106; simplify.
case (k = 107) => E107.
+ by rewrite E107 residue_point_value_107; simplify.
case (k = 108) => E108.
+ by rewrite E108 residue_point_value_108; simplify.
case (k = 109) => E109.
+ by rewrite E109 residue_point_value_109; simplify.
case (k = 110) => E110.
+ by rewrite E110 residue_point_value_110; simplify.
case (k = 111) => E111.
+ by rewrite E111 residue_point_value_111; simplify.
case (k = 112) => E112.
+ by rewrite E112 residue_point_value_112; simplify.
case (k = 113) => E113.
+ by rewrite E113 residue_point_value_113; simplify.
case (k = 114) => E114.
+ by rewrite E114 residue_point_value_114; simplify.
case (k = 115) => E115.
+ by rewrite E115 residue_point_value_115; simplify.
case (k = 116) => E116.
+ by rewrite E116 residue_point_value_116; simplify.
case (k = 117) => E117.
+ by rewrite E117 residue_point_value_117; simplify.
case (k = 118) => E118.
+ by rewrite E118 residue_point_value_118; simplify.
case (k = 119) => E119.
+ by rewrite E119 residue_point_value_119; simplify.
case (k = 120) => E120.
+ by rewrite E120 residue_point_value_120; simplify.
case (k = 121) => E121.
+ by rewrite E121 residue_point_value_121; simplify.
case (k = 122) => E122.
+ by rewrite E122 residue_point_value_122; simplify.
case (k = 123) => E123.
+ by rewrite E123 residue_point_value_123; simplify.
case (k = 124) => E124.
+ by rewrite E124 residue_point_value_124; simplify.
case (k = 125) => E125.
+ by rewrite E125 residue_point_value_125; simplify.
case (k = 126) => E126.
+ by rewrite E126 residue_point_value_126; simplify.
have -> : k = 127 by smt().
by rewrite residue_point_value_127; simplify.
qed.
