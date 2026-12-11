(* Generated root/evaluation-path certificate for layer 6. *)
require import AllCore IntDiv Ring MLDSALayer MLDSAFullView.
require import MLDSAFullInstances6 MLDSAEvaluationPoints.

lemma root_window_6 (b:int) :
  0 <= b < 64 =>
  MLDSALayer.roots (62) b = root_spec (64+b).
proof.
move=> Hb.
case (b = 0) => E0.
+ by rewrite E0 /= layer6_root_spec_0.
case (b = 1) => E1.
+ by rewrite E1 /= layer6_root_spec_1.
case (b = 2) => E2.
+ by rewrite E2 /= layer6_root_spec_2.
case (b = 3) => E3.
+ by rewrite E3 /= layer6_root_spec_3.
case (b = 4) => E4.
+ by rewrite E4 /= layer6_root_spec_4.
case (b = 5) => E5.
+ by rewrite E5 /= layer6_root_spec_5.
case (b = 6) => E6.
+ by rewrite E6 /= layer6_root_spec_6.
case (b = 7) => E7.
+ by rewrite E7 /= layer6_root_spec_7.
case (b = 8) => E8.
+ by rewrite E8 /= layer6_root_spec_8.
case (b = 9) => E9.
+ by rewrite E9 /= layer6_root_spec_9.
case (b = 10) => E10.
+ by rewrite E10 /= layer6_root_spec_10.
case (b = 11) => E11.
+ by rewrite E11 /= layer6_root_spec_11.
case (b = 12) => E12.
+ by rewrite E12 /= layer6_root_spec_12.
case (b = 13) => E13.
+ by rewrite E13 /= layer6_root_spec_13.
case (b = 14) => E14.
+ by rewrite E14 /= layer6_root_spec_14.
case (b = 15) => E15.
+ by rewrite E15 /= layer6_root_spec_15.
case (b = 16) => E16.
+ by rewrite E16 /= layer6_root_spec_16.
case (b = 17) => E17.
+ by rewrite E17 /= layer6_root_spec_17.
case (b = 18) => E18.
+ by rewrite E18 /= layer6_root_spec_18.
case (b = 19) => E19.
+ by rewrite E19 /= layer6_root_spec_19.
case (b = 20) => E20.
+ by rewrite E20 /= layer6_root_spec_20.
case (b = 21) => E21.
+ by rewrite E21 /= layer6_root_spec_21.
case (b = 22) => E22.
+ by rewrite E22 /= layer6_root_spec_22.
case (b = 23) => E23.
+ by rewrite E23 /= layer6_root_spec_23.
case (b = 24) => E24.
+ by rewrite E24 /= layer6_root_spec_24.
case (b = 25) => E25.
+ by rewrite E25 /= layer6_root_spec_25.
case (b = 26) => E26.
+ by rewrite E26 /= layer6_root_spec_26.
case (b = 27) => E27.
+ by rewrite E27 /= layer6_root_spec_27.
case (b = 28) => E28.
+ by rewrite E28 /= layer6_root_spec_28.
case (b = 29) => E29.
+ by rewrite E29 /= layer6_root_spec_29.
case (b = 30) => E30.
+ by rewrite E30 /= layer6_root_spec_30.
case (b = 31) => E31.
+ by rewrite E31 /= layer6_root_spec_31.
case (b = 32) => E32.
+ by rewrite E32 /= layer6_root_spec_32.
case (b = 33) => E33.
+ by rewrite E33 /= layer6_root_spec_33.
case (b = 34) => E34.
+ by rewrite E34 /= layer6_root_spec_34.
case (b = 35) => E35.
+ by rewrite E35 /= layer6_root_spec_35.
case (b = 36) => E36.
+ by rewrite E36 /= layer6_root_spec_36.
case (b = 37) => E37.
+ by rewrite E37 /= layer6_root_spec_37.
case (b = 38) => E38.
+ by rewrite E38 /= layer6_root_spec_38.
case (b = 39) => E39.
+ by rewrite E39 /= layer6_root_spec_39.
case (b = 40) => E40.
+ by rewrite E40 /= layer6_root_spec_40.
case (b = 41) => E41.
+ by rewrite E41 /= layer6_root_spec_41.
case (b = 42) => E42.
+ by rewrite E42 /= layer6_root_spec_42.
case (b = 43) => E43.
+ by rewrite E43 /= layer6_root_spec_43.
case (b = 44) => E44.
+ by rewrite E44 /= layer6_root_spec_44.
case (b = 45) => E45.
+ by rewrite E45 /= layer6_root_spec_45.
case (b = 46) => E46.
+ by rewrite E46 /= layer6_root_spec_46.
case (b = 47) => E47.
+ by rewrite E47 /= layer6_root_spec_47.
case (b = 48) => E48.
+ by rewrite E48 /= layer6_root_spec_48.
case (b = 49) => E49.
+ by rewrite E49 /= layer6_root_spec_49.
case (b = 50) => E50.
+ by rewrite E50 /= layer6_root_spec_50.
case (b = 51) => E51.
+ by rewrite E51 /= layer6_root_spec_51.
case (b = 52) => E52.
+ by rewrite E52 /= layer6_root_spec_52.
case (b = 53) => E53.
+ by rewrite E53 /= layer6_root_spec_53.
case (b = 54) => E54.
+ by rewrite E54 /= layer6_root_spec_54.
case (b = 55) => E55.
+ by rewrite E55 /= layer6_root_spec_55.
case (b = 56) => E56.
+ by rewrite E56 /= layer6_root_spec_56.
case (b = 57) => E57.
+ by rewrite E57 /= layer6_root_spec_57.
case (b = 58) => E58.
+ by rewrite E58 /= layer6_root_spec_58.
case (b = 59) => E59.
+ by rewrite E59 /= layer6_root_spec_59.
case (b = 60) => E60.
+ by rewrite E60 /= layer6_root_spec_60.
case (b = 61) => E61.
+ by rewrite E61 /= layer6_root_spec_61.
case (b = 62) => E62.
+ by rewrite E62 /= layer6_root_spec_62.
have -> : b = 63 by smt().
by rewrite /= layer6_root_spec_63.
qed.

lemma point_power_6 (k:int) :
  0 <= k < 256 =>
  evaluation_point k ^ 2 %% 8380417 =
    (if (k %/ 2) %% 2 = 0
     then MLDSALayer.roots (62) (k %/ 4)
     else -MLDSALayer.roots (62) (k %/ 4)) %% 8380417.
proof.
move=> Hk.
case (k = 0) => E0.
+ by rewrite E0 evaluation_point_value_0 /= layer6_root_0; simplify.
case (k = 1) => E1.
+ by rewrite E1 evaluation_point_value_1 /= layer6_root_0; simplify.
case (k = 2) => E2.
+ by rewrite E2 evaluation_point_value_2 /= layer6_root_0; simplify.
case (k = 3) => E3.
+ by rewrite E3 evaluation_point_value_3 /= layer6_root_0; simplify.
case (k = 4) => E4.
+ by rewrite E4 evaluation_point_value_4 /= layer6_root_1; simplify.
case (k = 5) => E5.
+ by rewrite E5 evaluation_point_value_5 /= layer6_root_1; simplify.
case (k = 6) => E6.
+ by rewrite E6 evaluation_point_value_6 /= layer6_root_1; simplify.
case (k = 7) => E7.
+ by rewrite E7 evaluation_point_value_7 /= layer6_root_1; simplify.
case (k = 8) => E8.
+ by rewrite E8 evaluation_point_value_8 /= layer6_root_2; simplify.
case (k = 9) => E9.
+ by rewrite E9 evaluation_point_value_9 /= layer6_root_2; simplify.
case (k = 10) => E10.
+ by rewrite E10 evaluation_point_value_10 /= layer6_root_2; simplify.
case (k = 11) => E11.
+ by rewrite E11 evaluation_point_value_11 /= layer6_root_2; simplify.
case (k = 12) => E12.
+ by rewrite E12 evaluation_point_value_12 /= layer6_root_3; simplify.
case (k = 13) => E13.
+ by rewrite E13 evaluation_point_value_13 /= layer6_root_3; simplify.
case (k = 14) => E14.
+ by rewrite E14 evaluation_point_value_14 /= layer6_root_3; simplify.
case (k = 15) => E15.
+ by rewrite E15 evaluation_point_value_15 /= layer6_root_3; simplify.
case (k = 16) => E16.
+ by rewrite E16 evaluation_point_value_16 /= layer6_root_4; simplify.
case (k = 17) => E17.
+ by rewrite E17 evaluation_point_value_17 /= layer6_root_4; simplify.
case (k = 18) => E18.
+ by rewrite E18 evaluation_point_value_18 /= layer6_root_4; simplify.
case (k = 19) => E19.
+ by rewrite E19 evaluation_point_value_19 /= layer6_root_4; simplify.
case (k = 20) => E20.
+ by rewrite E20 evaluation_point_value_20 /= layer6_root_5; simplify.
case (k = 21) => E21.
+ by rewrite E21 evaluation_point_value_21 /= layer6_root_5; simplify.
case (k = 22) => E22.
+ by rewrite E22 evaluation_point_value_22 /= layer6_root_5; simplify.
case (k = 23) => E23.
+ by rewrite E23 evaluation_point_value_23 /= layer6_root_5; simplify.
case (k = 24) => E24.
+ by rewrite E24 evaluation_point_value_24 /= layer6_root_6; simplify.
case (k = 25) => E25.
+ by rewrite E25 evaluation_point_value_25 /= layer6_root_6; simplify.
case (k = 26) => E26.
+ by rewrite E26 evaluation_point_value_26 /= layer6_root_6; simplify.
case (k = 27) => E27.
+ by rewrite E27 evaluation_point_value_27 /= layer6_root_6; simplify.
case (k = 28) => E28.
+ by rewrite E28 evaluation_point_value_28 /= layer6_root_7; simplify.
case (k = 29) => E29.
+ by rewrite E29 evaluation_point_value_29 /= layer6_root_7; simplify.
case (k = 30) => E30.
+ by rewrite E30 evaluation_point_value_30 /= layer6_root_7; simplify.
case (k = 31) => E31.
+ by rewrite E31 evaluation_point_value_31 /= layer6_root_7; simplify.
case (k = 32) => E32.
+ by rewrite E32 evaluation_point_value_32 /= layer6_root_8; simplify.
case (k = 33) => E33.
+ by rewrite E33 evaluation_point_value_33 /= layer6_root_8; simplify.
case (k = 34) => E34.
+ by rewrite E34 evaluation_point_value_34 /= layer6_root_8; simplify.
case (k = 35) => E35.
+ by rewrite E35 evaluation_point_value_35 /= layer6_root_8; simplify.
case (k = 36) => E36.
+ by rewrite E36 evaluation_point_value_36 /= layer6_root_9; simplify.
case (k = 37) => E37.
+ by rewrite E37 evaluation_point_value_37 /= layer6_root_9; simplify.
case (k = 38) => E38.
+ by rewrite E38 evaluation_point_value_38 /= layer6_root_9; simplify.
case (k = 39) => E39.
+ by rewrite E39 evaluation_point_value_39 /= layer6_root_9; simplify.
case (k = 40) => E40.
+ by rewrite E40 evaluation_point_value_40 /= layer6_root_10; simplify.
case (k = 41) => E41.
+ by rewrite E41 evaluation_point_value_41 /= layer6_root_10; simplify.
case (k = 42) => E42.
+ by rewrite E42 evaluation_point_value_42 /= layer6_root_10; simplify.
case (k = 43) => E43.
+ by rewrite E43 evaluation_point_value_43 /= layer6_root_10; simplify.
case (k = 44) => E44.
+ by rewrite E44 evaluation_point_value_44 /= layer6_root_11; simplify.
case (k = 45) => E45.
+ by rewrite E45 evaluation_point_value_45 /= layer6_root_11; simplify.
case (k = 46) => E46.
+ by rewrite E46 evaluation_point_value_46 /= layer6_root_11; simplify.
case (k = 47) => E47.
+ by rewrite E47 evaluation_point_value_47 /= layer6_root_11; simplify.
case (k = 48) => E48.
+ by rewrite E48 evaluation_point_value_48 /= layer6_root_12; simplify.
case (k = 49) => E49.
+ by rewrite E49 evaluation_point_value_49 /= layer6_root_12; simplify.
case (k = 50) => E50.
+ by rewrite E50 evaluation_point_value_50 /= layer6_root_12; simplify.
case (k = 51) => E51.
+ by rewrite E51 evaluation_point_value_51 /= layer6_root_12; simplify.
case (k = 52) => E52.
+ by rewrite E52 evaluation_point_value_52 /= layer6_root_13; simplify.
case (k = 53) => E53.
+ by rewrite E53 evaluation_point_value_53 /= layer6_root_13; simplify.
case (k = 54) => E54.
+ by rewrite E54 evaluation_point_value_54 /= layer6_root_13; simplify.
case (k = 55) => E55.
+ by rewrite E55 evaluation_point_value_55 /= layer6_root_13; simplify.
case (k = 56) => E56.
+ by rewrite E56 evaluation_point_value_56 /= layer6_root_14; simplify.
case (k = 57) => E57.
+ by rewrite E57 evaluation_point_value_57 /= layer6_root_14; simplify.
case (k = 58) => E58.
+ by rewrite E58 evaluation_point_value_58 /= layer6_root_14; simplify.
case (k = 59) => E59.
+ by rewrite E59 evaluation_point_value_59 /= layer6_root_14; simplify.
case (k = 60) => E60.
+ by rewrite E60 evaluation_point_value_60 /= layer6_root_15; simplify.
case (k = 61) => E61.
+ by rewrite E61 evaluation_point_value_61 /= layer6_root_15; simplify.
case (k = 62) => E62.
+ by rewrite E62 evaluation_point_value_62 /= layer6_root_15; simplify.
case (k = 63) => E63.
+ by rewrite E63 evaluation_point_value_63 /= layer6_root_15; simplify.
case (k = 64) => E64.
+ by rewrite E64 evaluation_point_value_64 /= layer6_root_16; simplify.
case (k = 65) => E65.
+ by rewrite E65 evaluation_point_value_65 /= layer6_root_16; simplify.
case (k = 66) => E66.
+ by rewrite E66 evaluation_point_value_66 /= layer6_root_16; simplify.
case (k = 67) => E67.
+ by rewrite E67 evaluation_point_value_67 /= layer6_root_16; simplify.
case (k = 68) => E68.
+ by rewrite E68 evaluation_point_value_68 /= layer6_root_17; simplify.
case (k = 69) => E69.
+ by rewrite E69 evaluation_point_value_69 /= layer6_root_17; simplify.
case (k = 70) => E70.
+ by rewrite E70 evaluation_point_value_70 /= layer6_root_17; simplify.
case (k = 71) => E71.
+ by rewrite E71 evaluation_point_value_71 /= layer6_root_17; simplify.
case (k = 72) => E72.
+ by rewrite E72 evaluation_point_value_72 /= layer6_root_18; simplify.
case (k = 73) => E73.
+ by rewrite E73 evaluation_point_value_73 /= layer6_root_18; simplify.
case (k = 74) => E74.
+ by rewrite E74 evaluation_point_value_74 /= layer6_root_18; simplify.
case (k = 75) => E75.
+ by rewrite E75 evaluation_point_value_75 /= layer6_root_18; simplify.
case (k = 76) => E76.
+ by rewrite E76 evaluation_point_value_76 /= layer6_root_19; simplify.
case (k = 77) => E77.
+ by rewrite E77 evaluation_point_value_77 /= layer6_root_19; simplify.
case (k = 78) => E78.
+ by rewrite E78 evaluation_point_value_78 /= layer6_root_19; simplify.
case (k = 79) => E79.
+ by rewrite E79 evaluation_point_value_79 /= layer6_root_19; simplify.
case (k = 80) => E80.
+ by rewrite E80 evaluation_point_value_80 /= layer6_root_20; simplify.
case (k = 81) => E81.
+ by rewrite E81 evaluation_point_value_81 /= layer6_root_20; simplify.
case (k = 82) => E82.
+ by rewrite E82 evaluation_point_value_82 /= layer6_root_20; simplify.
case (k = 83) => E83.
+ by rewrite E83 evaluation_point_value_83 /= layer6_root_20; simplify.
case (k = 84) => E84.
+ by rewrite E84 evaluation_point_value_84 /= layer6_root_21; simplify.
case (k = 85) => E85.
+ by rewrite E85 evaluation_point_value_85 /= layer6_root_21; simplify.
case (k = 86) => E86.
+ by rewrite E86 evaluation_point_value_86 /= layer6_root_21; simplify.
case (k = 87) => E87.
+ by rewrite E87 evaluation_point_value_87 /= layer6_root_21; simplify.
case (k = 88) => E88.
+ by rewrite E88 evaluation_point_value_88 /= layer6_root_22; simplify.
case (k = 89) => E89.
+ by rewrite E89 evaluation_point_value_89 /= layer6_root_22; simplify.
case (k = 90) => E90.
+ by rewrite E90 evaluation_point_value_90 /= layer6_root_22; simplify.
case (k = 91) => E91.
+ by rewrite E91 evaluation_point_value_91 /= layer6_root_22; simplify.
case (k = 92) => E92.
+ by rewrite E92 evaluation_point_value_92 /= layer6_root_23; simplify.
case (k = 93) => E93.
+ by rewrite E93 evaluation_point_value_93 /= layer6_root_23; simplify.
case (k = 94) => E94.
+ by rewrite E94 evaluation_point_value_94 /= layer6_root_23; simplify.
case (k = 95) => E95.
+ by rewrite E95 evaluation_point_value_95 /= layer6_root_23; simplify.
case (k = 96) => E96.
+ by rewrite E96 evaluation_point_value_96 /= layer6_root_24; simplify.
case (k = 97) => E97.
+ by rewrite E97 evaluation_point_value_97 /= layer6_root_24; simplify.
case (k = 98) => E98.
+ by rewrite E98 evaluation_point_value_98 /= layer6_root_24; simplify.
case (k = 99) => E99.
+ by rewrite E99 evaluation_point_value_99 /= layer6_root_24; simplify.
case (k = 100) => E100.
+ by rewrite E100 evaluation_point_value_100 /= layer6_root_25; simplify.
case (k = 101) => E101.
+ by rewrite E101 evaluation_point_value_101 /= layer6_root_25; simplify.
case (k = 102) => E102.
+ by rewrite E102 evaluation_point_value_102 /= layer6_root_25; simplify.
case (k = 103) => E103.
+ by rewrite E103 evaluation_point_value_103 /= layer6_root_25; simplify.
case (k = 104) => E104.
+ by rewrite E104 evaluation_point_value_104 /= layer6_root_26; simplify.
case (k = 105) => E105.
+ by rewrite E105 evaluation_point_value_105 /= layer6_root_26; simplify.
case (k = 106) => E106.
+ by rewrite E106 evaluation_point_value_106 /= layer6_root_26; simplify.
case (k = 107) => E107.
+ by rewrite E107 evaluation_point_value_107 /= layer6_root_26; simplify.
case (k = 108) => E108.
+ by rewrite E108 evaluation_point_value_108 /= layer6_root_27; simplify.
case (k = 109) => E109.
+ by rewrite E109 evaluation_point_value_109 /= layer6_root_27; simplify.
case (k = 110) => E110.
+ by rewrite E110 evaluation_point_value_110 /= layer6_root_27; simplify.
case (k = 111) => E111.
+ by rewrite E111 evaluation_point_value_111 /= layer6_root_27; simplify.
case (k = 112) => E112.
+ by rewrite E112 evaluation_point_value_112 /= layer6_root_28; simplify.
case (k = 113) => E113.
+ by rewrite E113 evaluation_point_value_113 /= layer6_root_28; simplify.
case (k = 114) => E114.
+ by rewrite E114 evaluation_point_value_114 /= layer6_root_28; simplify.
case (k = 115) => E115.
+ by rewrite E115 evaluation_point_value_115 /= layer6_root_28; simplify.
case (k = 116) => E116.
+ by rewrite E116 evaluation_point_value_116 /= layer6_root_29; simplify.
case (k = 117) => E117.
+ by rewrite E117 evaluation_point_value_117 /= layer6_root_29; simplify.
case (k = 118) => E118.
+ by rewrite E118 evaluation_point_value_118 /= layer6_root_29; simplify.
case (k = 119) => E119.
+ by rewrite E119 evaluation_point_value_119 /= layer6_root_29; simplify.
case (k = 120) => E120.
+ by rewrite E120 evaluation_point_value_120 /= layer6_root_30; simplify.
case (k = 121) => E121.
+ by rewrite E121 evaluation_point_value_121 /= layer6_root_30; simplify.
case (k = 122) => E122.
+ by rewrite E122 evaluation_point_value_122 /= layer6_root_30; simplify.
case (k = 123) => E123.
+ by rewrite E123 evaluation_point_value_123 /= layer6_root_30; simplify.
case (k = 124) => E124.
+ by rewrite E124 evaluation_point_value_124 /= layer6_root_31; simplify.
case (k = 125) => E125.
+ by rewrite E125 evaluation_point_value_125 /= layer6_root_31; simplify.
case (k = 126) => E126.
+ by rewrite E126 evaluation_point_value_126 /= layer6_root_31; simplify.
case (k = 127) => E127.
+ by rewrite E127 evaluation_point_value_127 /= layer6_root_31; simplify.
case (k = 128) => E128.
+ by rewrite E128 evaluation_point_value_128 /= layer6_root_32; simplify.
case (k = 129) => E129.
+ by rewrite E129 evaluation_point_value_129 /= layer6_root_32; simplify.
case (k = 130) => E130.
+ by rewrite E130 evaluation_point_value_130 /= layer6_root_32; simplify.
case (k = 131) => E131.
+ by rewrite E131 evaluation_point_value_131 /= layer6_root_32; simplify.
case (k = 132) => E132.
+ by rewrite E132 evaluation_point_value_132 /= layer6_root_33; simplify.
case (k = 133) => E133.
+ by rewrite E133 evaluation_point_value_133 /= layer6_root_33; simplify.
case (k = 134) => E134.
+ by rewrite E134 evaluation_point_value_134 /= layer6_root_33; simplify.
case (k = 135) => E135.
+ by rewrite E135 evaluation_point_value_135 /= layer6_root_33; simplify.
case (k = 136) => E136.
+ by rewrite E136 evaluation_point_value_136 /= layer6_root_34; simplify.
case (k = 137) => E137.
+ by rewrite E137 evaluation_point_value_137 /= layer6_root_34; simplify.
case (k = 138) => E138.
+ by rewrite E138 evaluation_point_value_138 /= layer6_root_34; simplify.
case (k = 139) => E139.
+ by rewrite E139 evaluation_point_value_139 /= layer6_root_34; simplify.
case (k = 140) => E140.
+ by rewrite E140 evaluation_point_value_140 /= layer6_root_35; simplify.
case (k = 141) => E141.
+ by rewrite E141 evaluation_point_value_141 /= layer6_root_35; simplify.
case (k = 142) => E142.
+ by rewrite E142 evaluation_point_value_142 /= layer6_root_35; simplify.
case (k = 143) => E143.
+ by rewrite E143 evaluation_point_value_143 /= layer6_root_35; simplify.
case (k = 144) => E144.
+ by rewrite E144 evaluation_point_value_144 /= layer6_root_36; simplify.
case (k = 145) => E145.
+ by rewrite E145 evaluation_point_value_145 /= layer6_root_36; simplify.
case (k = 146) => E146.
+ by rewrite E146 evaluation_point_value_146 /= layer6_root_36; simplify.
case (k = 147) => E147.
+ by rewrite E147 evaluation_point_value_147 /= layer6_root_36; simplify.
case (k = 148) => E148.
+ by rewrite E148 evaluation_point_value_148 /= layer6_root_37; simplify.
case (k = 149) => E149.
+ by rewrite E149 evaluation_point_value_149 /= layer6_root_37; simplify.
case (k = 150) => E150.
+ by rewrite E150 evaluation_point_value_150 /= layer6_root_37; simplify.
case (k = 151) => E151.
+ by rewrite E151 evaluation_point_value_151 /= layer6_root_37; simplify.
case (k = 152) => E152.
+ by rewrite E152 evaluation_point_value_152 /= layer6_root_38; simplify.
case (k = 153) => E153.
+ by rewrite E153 evaluation_point_value_153 /= layer6_root_38; simplify.
case (k = 154) => E154.
+ by rewrite E154 evaluation_point_value_154 /= layer6_root_38; simplify.
case (k = 155) => E155.
+ by rewrite E155 evaluation_point_value_155 /= layer6_root_38; simplify.
case (k = 156) => E156.
+ by rewrite E156 evaluation_point_value_156 /= layer6_root_39; simplify.
case (k = 157) => E157.
+ by rewrite E157 evaluation_point_value_157 /= layer6_root_39; simplify.
case (k = 158) => E158.
+ by rewrite E158 evaluation_point_value_158 /= layer6_root_39; simplify.
case (k = 159) => E159.
+ by rewrite E159 evaluation_point_value_159 /= layer6_root_39; simplify.
case (k = 160) => E160.
+ by rewrite E160 evaluation_point_value_160 /= layer6_root_40; simplify.
case (k = 161) => E161.
+ by rewrite E161 evaluation_point_value_161 /= layer6_root_40; simplify.
case (k = 162) => E162.
+ by rewrite E162 evaluation_point_value_162 /= layer6_root_40; simplify.
case (k = 163) => E163.
+ by rewrite E163 evaluation_point_value_163 /= layer6_root_40; simplify.
case (k = 164) => E164.
+ by rewrite E164 evaluation_point_value_164 /= layer6_root_41; simplify.
case (k = 165) => E165.
+ by rewrite E165 evaluation_point_value_165 /= layer6_root_41; simplify.
case (k = 166) => E166.
+ by rewrite E166 evaluation_point_value_166 /= layer6_root_41; simplify.
case (k = 167) => E167.
+ by rewrite E167 evaluation_point_value_167 /= layer6_root_41; simplify.
case (k = 168) => E168.
+ by rewrite E168 evaluation_point_value_168 /= layer6_root_42; simplify.
case (k = 169) => E169.
+ by rewrite E169 evaluation_point_value_169 /= layer6_root_42; simplify.
case (k = 170) => E170.
+ by rewrite E170 evaluation_point_value_170 /= layer6_root_42; simplify.
case (k = 171) => E171.
+ by rewrite E171 evaluation_point_value_171 /= layer6_root_42; simplify.
case (k = 172) => E172.
+ by rewrite E172 evaluation_point_value_172 /= layer6_root_43; simplify.
case (k = 173) => E173.
+ by rewrite E173 evaluation_point_value_173 /= layer6_root_43; simplify.
case (k = 174) => E174.
+ by rewrite E174 evaluation_point_value_174 /= layer6_root_43; simplify.
case (k = 175) => E175.
+ by rewrite E175 evaluation_point_value_175 /= layer6_root_43; simplify.
case (k = 176) => E176.
+ by rewrite E176 evaluation_point_value_176 /= layer6_root_44; simplify.
case (k = 177) => E177.
+ by rewrite E177 evaluation_point_value_177 /= layer6_root_44; simplify.
case (k = 178) => E178.
+ by rewrite E178 evaluation_point_value_178 /= layer6_root_44; simplify.
case (k = 179) => E179.
+ by rewrite E179 evaluation_point_value_179 /= layer6_root_44; simplify.
case (k = 180) => E180.
+ by rewrite E180 evaluation_point_value_180 /= layer6_root_45; simplify.
case (k = 181) => E181.
+ by rewrite E181 evaluation_point_value_181 /= layer6_root_45; simplify.
case (k = 182) => E182.
+ by rewrite E182 evaluation_point_value_182 /= layer6_root_45; simplify.
case (k = 183) => E183.
+ by rewrite E183 evaluation_point_value_183 /= layer6_root_45; simplify.
case (k = 184) => E184.
+ by rewrite E184 evaluation_point_value_184 /= layer6_root_46; simplify.
case (k = 185) => E185.
+ by rewrite E185 evaluation_point_value_185 /= layer6_root_46; simplify.
case (k = 186) => E186.
+ by rewrite E186 evaluation_point_value_186 /= layer6_root_46; simplify.
case (k = 187) => E187.
+ by rewrite E187 evaluation_point_value_187 /= layer6_root_46; simplify.
case (k = 188) => E188.
+ by rewrite E188 evaluation_point_value_188 /= layer6_root_47; simplify.
case (k = 189) => E189.
+ by rewrite E189 evaluation_point_value_189 /= layer6_root_47; simplify.
case (k = 190) => E190.
+ by rewrite E190 evaluation_point_value_190 /= layer6_root_47; simplify.
case (k = 191) => E191.
+ by rewrite E191 evaluation_point_value_191 /= layer6_root_47; simplify.
case (k = 192) => E192.
+ by rewrite E192 evaluation_point_value_192 /= layer6_root_48; simplify.
case (k = 193) => E193.
+ by rewrite E193 evaluation_point_value_193 /= layer6_root_48; simplify.
case (k = 194) => E194.
+ by rewrite E194 evaluation_point_value_194 /= layer6_root_48; simplify.
case (k = 195) => E195.
+ by rewrite E195 evaluation_point_value_195 /= layer6_root_48; simplify.
case (k = 196) => E196.
+ by rewrite E196 evaluation_point_value_196 /= layer6_root_49; simplify.
case (k = 197) => E197.
+ by rewrite E197 evaluation_point_value_197 /= layer6_root_49; simplify.
case (k = 198) => E198.
+ by rewrite E198 evaluation_point_value_198 /= layer6_root_49; simplify.
case (k = 199) => E199.
+ by rewrite E199 evaluation_point_value_199 /= layer6_root_49; simplify.
case (k = 200) => E200.
+ by rewrite E200 evaluation_point_value_200 /= layer6_root_50; simplify.
case (k = 201) => E201.
+ by rewrite E201 evaluation_point_value_201 /= layer6_root_50; simplify.
case (k = 202) => E202.
+ by rewrite E202 evaluation_point_value_202 /= layer6_root_50; simplify.
case (k = 203) => E203.
+ by rewrite E203 evaluation_point_value_203 /= layer6_root_50; simplify.
case (k = 204) => E204.
+ by rewrite E204 evaluation_point_value_204 /= layer6_root_51; simplify.
case (k = 205) => E205.
+ by rewrite E205 evaluation_point_value_205 /= layer6_root_51; simplify.
case (k = 206) => E206.
+ by rewrite E206 evaluation_point_value_206 /= layer6_root_51; simplify.
case (k = 207) => E207.
+ by rewrite E207 evaluation_point_value_207 /= layer6_root_51; simplify.
case (k = 208) => E208.
+ by rewrite E208 evaluation_point_value_208 /= layer6_root_52; simplify.
case (k = 209) => E209.
+ by rewrite E209 evaluation_point_value_209 /= layer6_root_52; simplify.
case (k = 210) => E210.
+ by rewrite E210 evaluation_point_value_210 /= layer6_root_52; simplify.
case (k = 211) => E211.
+ by rewrite E211 evaluation_point_value_211 /= layer6_root_52; simplify.
case (k = 212) => E212.
+ by rewrite E212 evaluation_point_value_212 /= layer6_root_53; simplify.
case (k = 213) => E213.
+ by rewrite E213 evaluation_point_value_213 /= layer6_root_53; simplify.
case (k = 214) => E214.
+ by rewrite E214 evaluation_point_value_214 /= layer6_root_53; simplify.
case (k = 215) => E215.
+ by rewrite E215 evaluation_point_value_215 /= layer6_root_53; simplify.
case (k = 216) => E216.
+ by rewrite E216 evaluation_point_value_216 /= layer6_root_54; simplify.
case (k = 217) => E217.
+ by rewrite E217 evaluation_point_value_217 /= layer6_root_54; simplify.
case (k = 218) => E218.
+ by rewrite E218 evaluation_point_value_218 /= layer6_root_54; simplify.
case (k = 219) => E219.
+ by rewrite E219 evaluation_point_value_219 /= layer6_root_54; simplify.
case (k = 220) => E220.
+ by rewrite E220 evaluation_point_value_220 /= layer6_root_55; simplify.
case (k = 221) => E221.
+ by rewrite E221 evaluation_point_value_221 /= layer6_root_55; simplify.
case (k = 222) => E222.
+ by rewrite E222 evaluation_point_value_222 /= layer6_root_55; simplify.
case (k = 223) => E223.
+ by rewrite E223 evaluation_point_value_223 /= layer6_root_55; simplify.
case (k = 224) => E224.
+ by rewrite E224 evaluation_point_value_224 /= layer6_root_56; simplify.
case (k = 225) => E225.
+ by rewrite E225 evaluation_point_value_225 /= layer6_root_56; simplify.
case (k = 226) => E226.
+ by rewrite E226 evaluation_point_value_226 /= layer6_root_56; simplify.
case (k = 227) => E227.
+ by rewrite E227 evaluation_point_value_227 /= layer6_root_56; simplify.
case (k = 228) => E228.
+ by rewrite E228 evaluation_point_value_228 /= layer6_root_57; simplify.
case (k = 229) => E229.
+ by rewrite E229 evaluation_point_value_229 /= layer6_root_57; simplify.
case (k = 230) => E230.
+ by rewrite E230 evaluation_point_value_230 /= layer6_root_57; simplify.
case (k = 231) => E231.
+ by rewrite E231 evaluation_point_value_231 /= layer6_root_57; simplify.
case (k = 232) => E232.
+ by rewrite E232 evaluation_point_value_232 /= layer6_root_58; simplify.
case (k = 233) => E233.
+ by rewrite E233 evaluation_point_value_233 /= layer6_root_58; simplify.
case (k = 234) => E234.
+ by rewrite E234 evaluation_point_value_234 /= layer6_root_58; simplify.
case (k = 235) => E235.
+ by rewrite E235 evaluation_point_value_235 /= layer6_root_58; simplify.
case (k = 236) => E236.
+ by rewrite E236 evaluation_point_value_236 /= layer6_root_59; simplify.
case (k = 237) => E237.
+ by rewrite E237 evaluation_point_value_237 /= layer6_root_59; simplify.
case (k = 238) => E238.
+ by rewrite E238 evaluation_point_value_238 /= layer6_root_59; simplify.
case (k = 239) => E239.
+ by rewrite E239 evaluation_point_value_239 /= layer6_root_59; simplify.
case (k = 240) => E240.
+ by rewrite E240 evaluation_point_value_240 /= layer6_root_60; simplify.
case (k = 241) => E241.
+ by rewrite E241 evaluation_point_value_241 /= layer6_root_60; simplify.
case (k = 242) => E242.
+ by rewrite E242 evaluation_point_value_242 /= layer6_root_60; simplify.
case (k = 243) => E243.
+ by rewrite E243 evaluation_point_value_243 /= layer6_root_60; simplify.
case (k = 244) => E244.
+ by rewrite E244 evaluation_point_value_244 /= layer6_root_61; simplify.
case (k = 245) => E245.
+ by rewrite E245 evaluation_point_value_245 /= layer6_root_61; simplify.
case (k = 246) => E246.
+ by rewrite E246 evaluation_point_value_246 /= layer6_root_61; simplify.
case (k = 247) => E247.
+ by rewrite E247 evaluation_point_value_247 /= layer6_root_61; simplify.
case (k = 248) => E248.
+ by rewrite E248 evaluation_point_value_248 /= layer6_root_62; simplify.
case (k = 249) => E249.
+ by rewrite E249 evaluation_point_value_249 /= layer6_root_62; simplify.
case (k = 250) => E250.
+ by rewrite E250 evaluation_point_value_250 /= layer6_root_62; simplify.
case (k = 251) => E251.
+ by rewrite E251 evaluation_point_value_251 /= layer6_root_62; simplify.
case (k = 252) => E252.
+ by rewrite E252 evaluation_point_value_252 /= layer6_root_63; simplify.
case (k = 253) => E253.
+ by rewrite E253 evaluation_point_value_253 /= layer6_root_63; simplify.
case (k = 254) => E254.
+ by rewrite E254 evaluation_point_value_254 /= layer6_root_63; simplify.
have -> : k = 255 by smt().
by rewrite evaluation_point_value_255 /= layer6_root_63; simplify.
qed.
