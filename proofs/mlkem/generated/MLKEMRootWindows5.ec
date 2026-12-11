(* Generated root/evaluation-path certificate for layer 5. *)
require import AllCore IntDiv Ring MLKEMLayer MLKEMFullView.
require import MLKEMFullInstances5 MLKEMResiduePoints.

lemma root_window_5 (b:int) :
  0 <= b < 32 =>
  MLKEMLayer.roots (31) b = root_spec (32+b).
proof.
move=> Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer5_root_spec_0.
case (b = 1) => E1.
+ by rewrite E1 /= layer5_root_spec_1.
case (b = 2) => E2.
+ by rewrite E2 /= layer5_root_spec_2.
case (b = 3) => E3.
+ by rewrite E3 /= layer5_root_spec_3.
case (b = 4) => E4.
+ by rewrite E4 /= layer5_root_spec_4.
case (b = 5) => E5.
+ by rewrite E5 /= layer5_root_spec_5.
case (b = 6) => E6.
+ by rewrite E6 /= layer5_root_spec_6.
case (b = 7) => E7.
+ by rewrite E7 /= layer5_root_spec_7.
case (b = 8) => E8.
+ by rewrite E8 /= layer5_root_spec_8.
case (b = 9) => E9.
+ by rewrite E9 /= layer5_root_spec_9.
case (b = 10) => E10.
+ by rewrite E10 /= layer5_root_spec_10.
case (b = 11) => E11.
+ by rewrite E11 /= layer5_root_spec_11.
case (b = 12) => E12.
+ by rewrite E12 /= layer5_root_spec_12.
case (b = 13) => E13.
+ by rewrite E13 /= layer5_root_spec_13.
case (b = 14) => E14.
+ by rewrite E14 /= layer5_root_spec_14.
case (b = 15) => E15.
+ by rewrite E15 /= layer5_root_spec_15.
case (b = 16) => E16.
+ by rewrite E16 /= layer5_root_spec_16.
case (b = 17) => E17.
+ by rewrite E17 /= layer5_root_spec_17.
case (b = 18) => E18.
+ by rewrite E18 /= layer5_root_spec_18.
case (b = 19) => E19.
+ by rewrite E19 /= layer5_root_spec_19.
case (b = 20) => E20.
+ by rewrite E20 /= layer5_root_spec_20.
case (b = 21) => E21.
+ by rewrite E21 /= layer5_root_spec_21.
case (b = 22) => E22.
+ by rewrite E22 /= layer5_root_spec_22.
case (b = 23) => E23.
+ by rewrite E23 /= layer5_root_spec_23.
case (b = 24) => E24.
+ by rewrite E24 /= layer5_root_spec_24.
case (b = 25) => E25.
+ by rewrite E25 /= layer5_root_spec_25.
case (b = 26) => E26.
+ by rewrite E26 /= layer5_root_spec_26.
case (b = 27) => E27.
+ by rewrite E27 /= layer5_root_spec_27.
case (b = 28) => E28.
+ by rewrite E28 /= layer5_root_spec_28.
case (b = 29) => E29.
+ by rewrite E29 /= layer5_root_spec_29.
case (b = 30) => E30.
+ by rewrite E30 /= layer5_root_spec_30.
have -> : b = 31 by smt().
by rewrite /= layer5_root_spec_31.
qed.

lemma point_power_5 (k:int) :
  0 <= k < 128 =>
  residue_point k ^ 2 %% 3329 =
    (if (k %/ 2) %% 2 = 0
     then MLKEMLayer.roots (31) (k %/ 4)
     else -MLKEMLayer.roots (31) (k %/ 4)) %% 3329.
proof.
move=> Hk.
case (k = 0) => E0.
+ by rewrite E0 residue_point_value_0 /= layer5_root_0; simplify.
case (k = 1) => E1.
+ by rewrite E1 residue_point_value_1 /= layer5_root_0; simplify.
case (k = 2) => E2.
+ by rewrite E2 residue_point_value_2 /= layer5_root_0; simplify.
case (k = 3) => E3.
+ by rewrite E3 residue_point_value_3 /= layer5_root_0; simplify.
case (k = 4) => E4.
+ by rewrite E4 residue_point_value_4 /= layer5_root_1; simplify.
case (k = 5) => E5.
+ by rewrite E5 residue_point_value_5 /= layer5_root_1; simplify.
case (k = 6) => E6.
+ by rewrite E6 residue_point_value_6 /= layer5_root_1; simplify.
case (k = 7) => E7.
+ by rewrite E7 residue_point_value_7 /= layer5_root_1; simplify.
case (k = 8) => E8.
+ by rewrite E8 residue_point_value_8 /= layer5_root_2; simplify.
case (k = 9) => E9.
+ by rewrite E9 residue_point_value_9 /= layer5_root_2; simplify.
case (k = 10) => E10.
+ by rewrite E10 residue_point_value_10 /= layer5_root_2; simplify.
case (k = 11) => E11.
+ by rewrite E11 residue_point_value_11 /= layer5_root_2; simplify.
case (k = 12) => E12.
+ by rewrite E12 residue_point_value_12 /= layer5_root_3; simplify.
case (k = 13) => E13.
+ by rewrite E13 residue_point_value_13 /= layer5_root_3; simplify.
case (k = 14) => E14.
+ by rewrite E14 residue_point_value_14 /= layer5_root_3; simplify.
case (k = 15) => E15.
+ by rewrite E15 residue_point_value_15 /= layer5_root_3; simplify.
case (k = 16) => E16.
+ by rewrite E16 residue_point_value_16 /= layer5_root_4; simplify.
case (k = 17) => E17.
+ by rewrite E17 residue_point_value_17 /= layer5_root_4; simplify.
case (k = 18) => E18.
+ by rewrite E18 residue_point_value_18 /= layer5_root_4; simplify.
case (k = 19) => E19.
+ by rewrite E19 residue_point_value_19 /= layer5_root_4; simplify.
case (k = 20) => E20.
+ by rewrite E20 residue_point_value_20 /= layer5_root_5; simplify.
case (k = 21) => E21.
+ by rewrite E21 residue_point_value_21 /= layer5_root_5; simplify.
case (k = 22) => E22.
+ by rewrite E22 residue_point_value_22 /= layer5_root_5; simplify.
case (k = 23) => E23.
+ by rewrite E23 residue_point_value_23 /= layer5_root_5; simplify.
case (k = 24) => E24.
+ by rewrite E24 residue_point_value_24 /= layer5_root_6; simplify.
case (k = 25) => E25.
+ by rewrite E25 residue_point_value_25 /= layer5_root_6; simplify.
case (k = 26) => E26.
+ by rewrite E26 residue_point_value_26 /= layer5_root_6; simplify.
case (k = 27) => E27.
+ by rewrite E27 residue_point_value_27 /= layer5_root_6; simplify.
case (k = 28) => E28.
+ by rewrite E28 residue_point_value_28 /= layer5_root_7; simplify.
case (k = 29) => E29.
+ by rewrite E29 residue_point_value_29 /= layer5_root_7; simplify.
case (k = 30) => E30.
+ by rewrite E30 residue_point_value_30 /= layer5_root_7; simplify.
case (k = 31) => E31.
+ by rewrite E31 residue_point_value_31 /= layer5_root_7; simplify.
case (k = 32) => E32.
+ by rewrite E32 residue_point_value_32 /= layer5_root_8; simplify.
case (k = 33) => E33.
+ by rewrite E33 residue_point_value_33 /= layer5_root_8; simplify.
case (k = 34) => E34.
+ by rewrite E34 residue_point_value_34 /= layer5_root_8; simplify.
case (k = 35) => E35.
+ by rewrite E35 residue_point_value_35 /= layer5_root_8; simplify.
case (k = 36) => E36.
+ by rewrite E36 residue_point_value_36 /= layer5_root_9; simplify.
case (k = 37) => E37.
+ by rewrite E37 residue_point_value_37 /= layer5_root_9; simplify.
case (k = 38) => E38.
+ by rewrite E38 residue_point_value_38 /= layer5_root_9; simplify.
case (k = 39) => E39.
+ by rewrite E39 residue_point_value_39 /= layer5_root_9; simplify.
case (k = 40) => E40.
+ by rewrite E40 residue_point_value_40 /= layer5_root_10; simplify.
case (k = 41) => E41.
+ by rewrite E41 residue_point_value_41 /= layer5_root_10; simplify.
case (k = 42) => E42.
+ by rewrite E42 residue_point_value_42 /= layer5_root_10; simplify.
case (k = 43) => E43.
+ by rewrite E43 residue_point_value_43 /= layer5_root_10; simplify.
case (k = 44) => E44.
+ by rewrite E44 residue_point_value_44 /= layer5_root_11; simplify.
case (k = 45) => E45.
+ by rewrite E45 residue_point_value_45 /= layer5_root_11; simplify.
case (k = 46) => E46.
+ by rewrite E46 residue_point_value_46 /= layer5_root_11; simplify.
case (k = 47) => E47.
+ by rewrite E47 residue_point_value_47 /= layer5_root_11; simplify.
case (k = 48) => E48.
+ by rewrite E48 residue_point_value_48 /= layer5_root_12; simplify.
case (k = 49) => E49.
+ by rewrite E49 residue_point_value_49 /= layer5_root_12; simplify.
case (k = 50) => E50.
+ by rewrite E50 residue_point_value_50 /= layer5_root_12; simplify.
case (k = 51) => E51.
+ by rewrite E51 residue_point_value_51 /= layer5_root_12; simplify.
case (k = 52) => E52.
+ by rewrite E52 residue_point_value_52 /= layer5_root_13; simplify.
case (k = 53) => E53.
+ by rewrite E53 residue_point_value_53 /= layer5_root_13; simplify.
case (k = 54) => E54.
+ by rewrite E54 residue_point_value_54 /= layer5_root_13; simplify.
case (k = 55) => E55.
+ by rewrite E55 residue_point_value_55 /= layer5_root_13; simplify.
case (k = 56) => E56.
+ by rewrite E56 residue_point_value_56 /= layer5_root_14; simplify.
case (k = 57) => E57.
+ by rewrite E57 residue_point_value_57 /= layer5_root_14; simplify.
case (k = 58) => E58.
+ by rewrite E58 residue_point_value_58 /= layer5_root_14; simplify.
case (k = 59) => E59.
+ by rewrite E59 residue_point_value_59 /= layer5_root_14; simplify.
case (k = 60) => E60.
+ by rewrite E60 residue_point_value_60 /= layer5_root_15; simplify.
case (k = 61) => E61.
+ by rewrite E61 residue_point_value_61 /= layer5_root_15; simplify.
case (k = 62) => E62.
+ by rewrite E62 residue_point_value_62 /= layer5_root_15; simplify.
case (k = 63) => E63.
+ by rewrite E63 residue_point_value_63 /= layer5_root_15; simplify.
case (k = 64) => E64.
+ by rewrite E64 residue_point_value_64 /= layer5_root_16; simplify.
case (k = 65) => E65.
+ by rewrite E65 residue_point_value_65 /= layer5_root_16; simplify.
case (k = 66) => E66.
+ by rewrite E66 residue_point_value_66 /= layer5_root_16; simplify.
case (k = 67) => E67.
+ by rewrite E67 residue_point_value_67 /= layer5_root_16; simplify.
case (k = 68) => E68.
+ by rewrite E68 residue_point_value_68 /= layer5_root_17; simplify.
case (k = 69) => E69.
+ by rewrite E69 residue_point_value_69 /= layer5_root_17; simplify.
case (k = 70) => E70.
+ by rewrite E70 residue_point_value_70 /= layer5_root_17; simplify.
case (k = 71) => E71.
+ by rewrite E71 residue_point_value_71 /= layer5_root_17; simplify.
case (k = 72) => E72.
+ by rewrite E72 residue_point_value_72 /= layer5_root_18; simplify.
case (k = 73) => E73.
+ by rewrite E73 residue_point_value_73 /= layer5_root_18; simplify.
case (k = 74) => E74.
+ by rewrite E74 residue_point_value_74 /= layer5_root_18; simplify.
case (k = 75) => E75.
+ by rewrite E75 residue_point_value_75 /= layer5_root_18; simplify.
case (k = 76) => E76.
+ by rewrite E76 residue_point_value_76 /= layer5_root_19; simplify.
case (k = 77) => E77.
+ by rewrite E77 residue_point_value_77 /= layer5_root_19; simplify.
case (k = 78) => E78.
+ by rewrite E78 residue_point_value_78 /= layer5_root_19; simplify.
case (k = 79) => E79.
+ by rewrite E79 residue_point_value_79 /= layer5_root_19; simplify.
case (k = 80) => E80.
+ by rewrite E80 residue_point_value_80 /= layer5_root_20; simplify.
case (k = 81) => E81.
+ by rewrite E81 residue_point_value_81 /= layer5_root_20; simplify.
case (k = 82) => E82.
+ by rewrite E82 residue_point_value_82 /= layer5_root_20; simplify.
case (k = 83) => E83.
+ by rewrite E83 residue_point_value_83 /= layer5_root_20; simplify.
case (k = 84) => E84.
+ by rewrite E84 residue_point_value_84 /= layer5_root_21; simplify.
case (k = 85) => E85.
+ by rewrite E85 residue_point_value_85 /= layer5_root_21; simplify.
case (k = 86) => E86.
+ by rewrite E86 residue_point_value_86 /= layer5_root_21; simplify.
case (k = 87) => E87.
+ by rewrite E87 residue_point_value_87 /= layer5_root_21; simplify.
case (k = 88) => E88.
+ by rewrite E88 residue_point_value_88 /= layer5_root_22; simplify.
case (k = 89) => E89.
+ by rewrite E89 residue_point_value_89 /= layer5_root_22; simplify.
case (k = 90) => E90.
+ by rewrite E90 residue_point_value_90 /= layer5_root_22; simplify.
case (k = 91) => E91.
+ by rewrite E91 residue_point_value_91 /= layer5_root_22; simplify.
case (k = 92) => E92.
+ by rewrite E92 residue_point_value_92 /= layer5_root_23; simplify.
case (k = 93) => E93.
+ by rewrite E93 residue_point_value_93 /= layer5_root_23; simplify.
case (k = 94) => E94.
+ by rewrite E94 residue_point_value_94 /= layer5_root_23; simplify.
case (k = 95) => E95.
+ by rewrite E95 residue_point_value_95 /= layer5_root_23; simplify.
case (k = 96) => E96.
+ by rewrite E96 residue_point_value_96 /= layer5_root_24; simplify.
case (k = 97) => E97.
+ by rewrite E97 residue_point_value_97 /= layer5_root_24; simplify.
case (k = 98) => E98.
+ by rewrite E98 residue_point_value_98 /= layer5_root_24; simplify.
case (k = 99) => E99.
+ by rewrite E99 residue_point_value_99 /= layer5_root_24; simplify.
case (k = 100) => E100.
+ by rewrite E100 residue_point_value_100 /= layer5_root_25; simplify.
case (k = 101) => E101.
+ by rewrite E101 residue_point_value_101 /= layer5_root_25; simplify.
case (k = 102) => E102.
+ by rewrite E102 residue_point_value_102 /= layer5_root_25; simplify.
case (k = 103) => E103.
+ by rewrite E103 residue_point_value_103 /= layer5_root_25; simplify.
case (k = 104) => E104.
+ by rewrite E104 residue_point_value_104 /= layer5_root_26; simplify.
case (k = 105) => E105.
+ by rewrite E105 residue_point_value_105 /= layer5_root_26; simplify.
case (k = 106) => E106.
+ by rewrite E106 residue_point_value_106 /= layer5_root_26; simplify.
case (k = 107) => E107.
+ by rewrite E107 residue_point_value_107 /= layer5_root_26; simplify.
case (k = 108) => E108.
+ by rewrite E108 residue_point_value_108 /= layer5_root_27; simplify.
case (k = 109) => E109.
+ by rewrite E109 residue_point_value_109 /= layer5_root_27; simplify.
case (k = 110) => E110.
+ by rewrite E110 residue_point_value_110 /= layer5_root_27; simplify.
case (k = 111) => E111.
+ by rewrite E111 residue_point_value_111 /= layer5_root_27; simplify.
case (k = 112) => E112.
+ by rewrite E112 residue_point_value_112 /= layer5_root_28; simplify.
case (k = 113) => E113.
+ by rewrite E113 residue_point_value_113 /= layer5_root_28; simplify.
case (k = 114) => E114.
+ by rewrite E114 residue_point_value_114 /= layer5_root_28; simplify.
case (k = 115) => E115.
+ by rewrite E115 residue_point_value_115 /= layer5_root_28; simplify.
case (k = 116) => E116.
+ by rewrite E116 residue_point_value_116 /= layer5_root_29; simplify.
case (k = 117) => E117.
+ by rewrite E117 residue_point_value_117 /= layer5_root_29; simplify.
case (k = 118) => E118.
+ by rewrite E118 residue_point_value_118 /= layer5_root_29; simplify.
case (k = 119) => E119.
+ by rewrite E119 residue_point_value_119 /= layer5_root_29; simplify.
case (k = 120) => E120.
+ by rewrite E120 residue_point_value_120 /= layer5_root_30; simplify.
case (k = 121) => E121.
+ by rewrite E121 residue_point_value_121 /= layer5_root_30; simplify.
case (k = 122) => E122.
+ by rewrite E122 residue_point_value_122 /= layer5_root_30; simplify.
case (k = 123) => E123.
+ by rewrite E123 residue_point_value_123 /= layer5_root_30; simplify.
case (k = 124) => E124.
+ by rewrite E124 residue_point_value_124 /= layer5_root_31; simplify.
case (k = 125) => E125.
+ by rewrite E125 residue_point_value_125 /= layer5_root_31; simplify.
case (k = 126) => E126.
+ by rewrite E126 residue_point_value_126 /= layer5_root_31; simplify.
have -> : k = 127 by smt().
by rewrite residue_point_value_127 /= layer5_root_31; simplify.
qed.
