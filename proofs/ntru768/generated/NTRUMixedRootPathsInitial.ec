(* Generated concrete path certificate; integer arithmetic only. *)
require import AllCore IntDiv List Ring NTRUMixedResiduePoints.

lemma initial_path (k:int) : 0<=k<192 =>
  leaf_point k^96 %% 3457 =
    (if k<96 then initial_root else initial_other_root) %% 3457.
proof.
move=> Hk.
case (k = 0) => E0.
+ by rewrite E0 leaf_point_value_0 /initial_other_root /initial_root; simplify.
case (k = 1) => E1.
+ by rewrite E1 leaf_point_value_1 /initial_other_root /initial_root; simplify.
case (k = 2) => E2.
+ by rewrite E2 leaf_point_value_2 /initial_other_root /initial_root; simplify.
case (k = 3) => E3.
+ by rewrite E3 leaf_point_value_3 /initial_other_root /initial_root; simplify.
case (k = 4) => E4.
+ by rewrite E4 leaf_point_value_4 /initial_other_root /initial_root; simplify.
case (k = 5) => E5.
+ by rewrite E5 leaf_point_value_5 /initial_other_root /initial_root; simplify.
case (k = 6) => E6.
+ by rewrite E6 leaf_point_value_6 /initial_other_root /initial_root; simplify.
case (k = 7) => E7.
+ by rewrite E7 leaf_point_value_7 /initial_other_root /initial_root; simplify.
case (k = 8) => E8.
+ by rewrite E8 leaf_point_value_8 /initial_other_root /initial_root; simplify.
case (k = 9) => E9.
+ by rewrite E9 leaf_point_value_9 /initial_other_root /initial_root; simplify.
case (k = 10) => E10.
+ by rewrite E10 leaf_point_value_10 /initial_other_root /initial_root; simplify.
case (k = 11) => E11.
+ by rewrite E11 leaf_point_value_11 /initial_other_root /initial_root; simplify.
case (k = 12) => E12.
+ by rewrite E12 leaf_point_value_12 /initial_other_root /initial_root; simplify.
case (k = 13) => E13.
+ by rewrite E13 leaf_point_value_13 /initial_other_root /initial_root; simplify.
case (k = 14) => E14.
+ by rewrite E14 leaf_point_value_14 /initial_other_root /initial_root; simplify.
case (k = 15) => E15.
+ by rewrite E15 leaf_point_value_15 /initial_other_root /initial_root; simplify.
case (k = 16) => E16.
+ by rewrite E16 leaf_point_value_16 /initial_other_root /initial_root; simplify.
case (k = 17) => E17.
+ by rewrite E17 leaf_point_value_17 /initial_other_root /initial_root; simplify.
case (k = 18) => E18.
+ by rewrite E18 leaf_point_value_18 /initial_other_root /initial_root; simplify.
case (k = 19) => E19.
+ by rewrite E19 leaf_point_value_19 /initial_other_root /initial_root; simplify.
case (k = 20) => E20.
+ by rewrite E20 leaf_point_value_20 /initial_other_root /initial_root; simplify.
case (k = 21) => E21.
+ by rewrite E21 leaf_point_value_21 /initial_other_root /initial_root; simplify.
case (k = 22) => E22.
+ by rewrite E22 leaf_point_value_22 /initial_other_root /initial_root; simplify.
case (k = 23) => E23.
+ by rewrite E23 leaf_point_value_23 /initial_other_root /initial_root; simplify.
case (k = 24) => E24.
+ by rewrite E24 leaf_point_value_24 /initial_other_root /initial_root; simplify.
case (k = 25) => E25.
+ by rewrite E25 leaf_point_value_25 /initial_other_root /initial_root; simplify.
case (k = 26) => E26.
+ by rewrite E26 leaf_point_value_26 /initial_other_root /initial_root; simplify.
case (k = 27) => E27.
+ by rewrite E27 leaf_point_value_27 /initial_other_root /initial_root; simplify.
case (k = 28) => E28.
+ by rewrite E28 leaf_point_value_28 /initial_other_root /initial_root; simplify.
case (k = 29) => E29.
+ by rewrite E29 leaf_point_value_29 /initial_other_root /initial_root; simplify.
case (k = 30) => E30.
+ by rewrite E30 leaf_point_value_30 /initial_other_root /initial_root; simplify.
case (k = 31) => E31.
+ by rewrite E31 leaf_point_value_31 /initial_other_root /initial_root; simplify.
case (k = 32) => E32.
+ by rewrite E32 leaf_point_value_32 /initial_other_root /initial_root; simplify.
case (k = 33) => E33.
+ by rewrite E33 leaf_point_value_33 /initial_other_root /initial_root; simplify.
case (k = 34) => E34.
+ by rewrite E34 leaf_point_value_34 /initial_other_root /initial_root; simplify.
case (k = 35) => E35.
+ by rewrite E35 leaf_point_value_35 /initial_other_root /initial_root; simplify.
case (k = 36) => E36.
+ by rewrite E36 leaf_point_value_36 /initial_other_root /initial_root; simplify.
case (k = 37) => E37.
+ by rewrite E37 leaf_point_value_37 /initial_other_root /initial_root; simplify.
case (k = 38) => E38.
+ by rewrite E38 leaf_point_value_38 /initial_other_root /initial_root; simplify.
case (k = 39) => E39.
+ by rewrite E39 leaf_point_value_39 /initial_other_root /initial_root; simplify.
case (k = 40) => E40.
+ by rewrite E40 leaf_point_value_40 /initial_other_root /initial_root; simplify.
case (k = 41) => E41.
+ by rewrite E41 leaf_point_value_41 /initial_other_root /initial_root; simplify.
case (k = 42) => E42.
+ by rewrite E42 leaf_point_value_42 /initial_other_root /initial_root; simplify.
case (k = 43) => E43.
+ by rewrite E43 leaf_point_value_43 /initial_other_root /initial_root; simplify.
case (k = 44) => E44.
+ by rewrite E44 leaf_point_value_44 /initial_other_root /initial_root; simplify.
case (k = 45) => E45.
+ by rewrite E45 leaf_point_value_45 /initial_other_root /initial_root; simplify.
case (k = 46) => E46.
+ by rewrite E46 leaf_point_value_46 /initial_other_root /initial_root; simplify.
case (k = 47) => E47.
+ by rewrite E47 leaf_point_value_47 /initial_other_root /initial_root; simplify.
case (k = 48) => E48.
+ by rewrite E48 leaf_point_value_48 /initial_other_root /initial_root; simplify.
case (k = 49) => E49.
+ by rewrite E49 leaf_point_value_49 /initial_other_root /initial_root; simplify.
case (k = 50) => E50.
+ by rewrite E50 leaf_point_value_50 /initial_other_root /initial_root; simplify.
case (k = 51) => E51.
+ by rewrite E51 leaf_point_value_51 /initial_other_root /initial_root; simplify.
case (k = 52) => E52.
+ by rewrite E52 leaf_point_value_52 /initial_other_root /initial_root; simplify.
case (k = 53) => E53.
+ by rewrite E53 leaf_point_value_53 /initial_other_root /initial_root; simplify.
case (k = 54) => E54.
+ by rewrite E54 leaf_point_value_54 /initial_other_root /initial_root; simplify.
case (k = 55) => E55.
+ by rewrite E55 leaf_point_value_55 /initial_other_root /initial_root; simplify.
case (k = 56) => E56.
+ by rewrite E56 leaf_point_value_56 /initial_other_root /initial_root; simplify.
case (k = 57) => E57.
+ by rewrite E57 leaf_point_value_57 /initial_other_root /initial_root; simplify.
case (k = 58) => E58.
+ by rewrite E58 leaf_point_value_58 /initial_other_root /initial_root; simplify.
case (k = 59) => E59.
+ by rewrite E59 leaf_point_value_59 /initial_other_root /initial_root; simplify.
case (k = 60) => E60.
+ by rewrite E60 leaf_point_value_60 /initial_other_root /initial_root; simplify.
case (k = 61) => E61.
+ by rewrite E61 leaf_point_value_61 /initial_other_root /initial_root; simplify.
case (k = 62) => E62.
+ by rewrite E62 leaf_point_value_62 /initial_other_root /initial_root; simplify.
case (k = 63) => E63.
+ by rewrite E63 leaf_point_value_63 /initial_other_root /initial_root; simplify.
case (k = 64) => E64.
+ by rewrite E64 leaf_point_value_64 /initial_other_root /initial_root; simplify.
case (k = 65) => E65.
+ by rewrite E65 leaf_point_value_65 /initial_other_root /initial_root; simplify.
case (k = 66) => E66.
+ by rewrite E66 leaf_point_value_66 /initial_other_root /initial_root; simplify.
case (k = 67) => E67.
+ by rewrite E67 leaf_point_value_67 /initial_other_root /initial_root; simplify.
case (k = 68) => E68.
+ by rewrite E68 leaf_point_value_68 /initial_other_root /initial_root; simplify.
case (k = 69) => E69.
+ by rewrite E69 leaf_point_value_69 /initial_other_root /initial_root; simplify.
case (k = 70) => E70.
+ by rewrite E70 leaf_point_value_70 /initial_other_root /initial_root; simplify.
case (k = 71) => E71.
+ by rewrite E71 leaf_point_value_71 /initial_other_root /initial_root; simplify.
case (k = 72) => E72.
+ by rewrite E72 leaf_point_value_72 /initial_other_root /initial_root; simplify.
case (k = 73) => E73.
+ by rewrite E73 leaf_point_value_73 /initial_other_root /initial_root; simplify.
case (k = 74) => E74.
+ by rewrite E74 leaf_point_value_74 /initial_other_root /initial_root; simplify.
case (k = 75) => E75.
+ by rewrite E75 leaf_point_value_75 /initial_other_root /initial_root; simplify.
case (k = 76) => E76.
+ by rewrite E76 leaf_point_value_76 /initial_other_root /initial_root; simplify.
case (k = 77) => E77.
+ by rewrite E77 leaf_point_value_77 /initial_other_root /initial_root; simplify.
case (k = 78) => E78.
+ by rewrite E78 leaf_point_value_78 /initial_other_root /initial_root; simplify.
case (k = 79) => E79.
+ by rewrite E79 leaf_point_value_79 /initial_other_root /initial_root; simplify.
case (k = 80) => E80.
+ by rewrite E80 leaf_point_value_80 /initial_other_root /initial_root; simplify.
case (k = 81) => E81.
+ by rewrite E81 leaf_point_value_81 /initial_other_root /initial_root; simplify.
case (k = 82) => E82.
+ by rewrite E82 leaf_point_value_82 /initial_other_root /initial_root; simplify.
case (k = 83) => E83.
+ by rewrite E83 leaf_point_value_83 /initial_other_root /initial_root; simplify.
case (k = 84) => E84.
+ by rewrite E84 leaf_point_value_84 /initial_other_root /initial_root; simplify.
case (k = 85) => E85.
+ by rewrite E85 leaf_point_value_85 /initial_other_root /initial_root; simplify.
case (k = 86) => E86.
+ by rewrite E86 leaf_point_value_86 /initial_other_root /initial_root; simplify.
case (k = 87) => E87.
+ by rewrite E87 leaf_point_value_87 /initial_other_root /initial_root; simplify.
case (k = 88) => E88.
+ by rewrite E88 leaf_point_value_88 /initial_other_root /initial_root; simplify.
case (k = 89) => E89.
+ by rewrite E89 leaf_point_value_89 /initial_other_root /initial_root; simplify.
case (k = 90) => E90.
+ by rewrite E90 leaf_point_value_90 /initial_other_root /initial_root; simplify.
case (k = 91) => E91.
+ by rewrite E91 leaf_point_value_91 /initial_other_root /initial_root; simplify.
case (k = 92) => E92.
+ by rewrite E92 leaf_point_value_92 /initial_other_root /initial_root; simplify.
case (k = 93) => E93.
+ by rewrite E93 leaf_point_value_93 /initial_other_root /initial_root; simplify.
case (k = 94) => E94.
+ by rewrite E94 leaf_point_value_94 /initial_other_root /initial_root; simplify.
case (k = 95) => E95.
+ by rewrite E95 leaf_point_value_95 /initial_other_root /initial_root; simplify.
case (k = 96) => E96.
+ by rewrite E96 leaf_point_value_96 /initial_other_root /initial_root; simplify.
case (k = 97) => E97.
+ by rewrite E97 leaf_point_value_97 /initial_other_root /initial_root; simplify.
case (k = 98) => E98.
+ by rewrite E98 leaf_point_value_98 /initial_other_root /initial_root; simplify.
case (k = 99) => E99.
+ by rewrite E99 leaf_point_value_99 /initial_other_root /initial_root; simplify.
case (k = 100) => E100.
+ by rewrite E100 leaf_point_value_100 /initial_other_root /initial_root; simplify.
case (k = 101) => E101.
+ by rewrite E101 leaf_point_value_101 /initial_other_root /initial_root; simplify.
case (k = 102) => E102.
+ by rewrite E102 leaf_point_value_102 /initial_other_root /initial_root; simplify.
case (k = 103) => E103.
+ by rewrite E103 leaf_point_value_103 /initial_other_root /initial_root; simplify.
case (k = 104) => E104.
+ by rewrite E104 leaf_point_value_104 /initial_other_root /initial_root; simplify.
case (k = 105) => E105.
+ by rewrite E105 leaf_point_value_105 /initial_other_root /initial_root; simplify.
case (k = 106) => E106.
+ by rewrite E106 leaf_point_value_106 /initial_other_root /initial_root; simplify.
case (k = 107) => E107.
+ by rewrite E107 leaf_point_value_107 /initial_other_root /initial_root; simplify.
case (k = 108) => E108.
+ by rewrite E108 leaf_point_value_108 /initial_other_root /initial_root; simplify.
case (k = 109) => E109.
+ by rewrite E109 leaf_point_value_109 /initial_other_root /initial_root; simplify.
case (k = 110) => E110.
+ by rewrite E110 leaf_point_value_110 /initial_other_root /initial_root; simplify.
case (k = 111) => E111.
+ by rewrite E111 leaf_point_value_111 /initial_other_root /initial_root; simplify.
case (k = 112) => E112.
+ by rewrite E112 leaf_point_value_112 /initial_other_root /initial_root; simplify.
case (k = 113) => E113.
+ by rewrite E113 leaf_point_value_113 /initial_other_root /initial_root; simplify.
case (k = 114) => E114.
+ by rewrite E114 leaf_point_value_114 /initial_other_root /initial_root; simplify.
case (k = 115) => E115.
+ by rewrite E115 leaf_point_value_115 /initial_other_root /initial_root; simplify.
case (k = 116) => E116.
+ by rewrite E116 leaf_point_value_116 /initial_other_root /initial_root; simplify.
case (k = 117) => E117.
+ by rewrite E117 leaf_point_value_117 /initial_other_root /initial_root; simplify.
case (k = 118) => E118.
+ by rewrite E118 leaf_point_value_118 /initial_other_root /initial_root; simplify.
case (k = 119) => E119.
+ by rewrite E119 leaf_point_value_119 /initial_other_root /initial_root; simplify.
case (k = 120) => E120.
+ by rewrite E120 leaf_point_value_120 /initial_other_root /initial_root; simplify.
case (k = 121) => E121.
+ by rewrite E121 leaf_point_value_121 /initial_other_root /initial_root; simplify.
case (k = 122) => E122.
+ by rewrite E122 leaf_point_value_122 /initial_other_root /initial_root; simplify.
case (k = 123) => E123.
+ by rewrite E123 leaf_point_value_123 /initial_other_root /initial_root; simplify.
case (k = 124) => E124.
+ by rewrite E124 leaf_point_value_124 /initial_other_root /initial_root; simplify.
case (k = 125) => E125.
+ by rewrite E125 leaf_point_value_125 /initial_other_root /initial_root; simplify.
case (k = 126) => E126.
+ by rewrite E126 leaf_point_value_126 /initial_other_root /initial_root; simplify.
case (k = 127) => E127.
+ by rewrite E127 leaf_point_value_127 /initial_other_root /initial_root; simplify.
case (k = 128) => E128.
+ by rewrite E128 leaf_point_value_128 /initial_other_root /initial_root; simplify.
case (k = 129) => E129.
+ by rewrite E129 leaf_point_value_129 /initial_other_root /initial_root; simplify.
case (k = 130) => E130.
+ by rewrite E130 leaf_point_value_130 /initial_other_root /initial_root; simplify.
case (k = 131) => E131.
+ by rewrite E131 leaf_point_value_131 /initial_other_root /initial_root; simplify.
case (k = 132) => E132.
+ by rewrite E132 leaf_point_value_132 /initial_other_root /initial_root; simplify.
case (k = 133) => E133.
+ by rewrite E133 leaf_point_value_133 /initial_other_root /initial_root; simplify.
case (k = 134) => E134.
+ by rewrite E134 leaf_point_value_134 /initial_other_root /initial_root; simplify.
case (k = 135) => E135.
+ by rewrite E135 leaf_point_value_135 /initial_other_root /initial_root; simplify.
case (k = 136) => E136.
+ by rewrite E136 leaf_point_value_136 /initial_other_root /initial_root; simplify.
case (k = 137) => E137.
+ by rewrite E137 leaf_point_value_137 /initial_other_root /initial_root; simplify.
case (k = 138) => E138.
+ by rewrite E138 leaf_point_value_138 /initial_other_root /initial_root; simplify.
case (k = 139) => E139.
+ by rewrite E139 leaf_point_value_139 /initial_other_root /initial_root; simplify.
case (k = 140) => E140.
+ by rewrite E140 leaf_point_value_140 /initial_other_root /initial_root; simplify.
case (k = 141) => E141.
+ by rewrite E141 leaf_point_value_141 /initial_other_root /initial_root; simplify.
case (k = 142) => E142.
+ by rewrite E142 leaf_point_value_142 /initial_other_root /initial_root; simplify.
case (k = 143) => E143.
+ by rewrite E143 leaf_point_value_143 /initial_other_root /initial_root; simplify.
case (k = 144) => E144.
+ by rewrite E144 leaf_point_value_144 /initial_other_root /initial_root; simplify.
case (k = 145) => E145.
+ by rewrite E145 leaf_point_value_145 /initial_other_root /initial_root; simplify.
case (k = 146) => E146.
+ by rewrite E146 leaf_point_value_146 /initial_other_root /initial_root; simplify.
case (k = 147) => E147.
+ by rewrite E147 leaf_point_value_147 /initial_other_root /initial_root; simplify.
case (k = 148) => E148.
+ by rewrite E148 leaf_point_value_148 /initial_other_root /initial_root; simplify.
case (k = 149) => E149.
+ by rewrite E149 leaf_point_value_149 /initial_other_root /initial_root; simplify.
case (k = 150) => E150.
+ by rewrite E150 leaf_point_value_150 /initial_other_root /initial_root; simplify.
case (k = 151) => E151.
+ by rewrite E151 leaf_point_value_151 /initial_other_root /initial_root; simplify.
case (k = 152) => E152.
+ by rewrite E152 leaf_point_value_152 /initial_other_root /initial_root; simplify.
case (k = 153) => E153.
+ by rewrite E153 leaf_point_value_153 /initial_other_root /initial_root; simplify.
case (k = 154) => E154.
+ by rewrite E154 leaf_point_value_154 /initial_other_root /initial_root; simplify.
case (k = 155) => E155.
+ by rewrite E155 leaf_point_value_155 /initial_other_root /initial_root; simplify.
case (k = 156) => E156.
+ by rewrite E156 leaf_point_value_156 /initial_other_root /initial_root; simplify.
case (k = 157) => E157.
+ by rewrite E157 leaf_point_value_157 /initial_other_root /initial_root; simplify.
case (k = 158) => E158.
+ by rewrite E158 leaf_point_value_158 /initial_other_root /initial_root; simplify.
case (k = 159) => E159.
+ by rewrite E159 leaf_point_value_159 /initial_other_root /initial_root; simplify.
case (k = 160) => E160.
+ by rewrite E160 leaf_point_value_160 /initial_other_root /initial_root; simplify.
case (k = 161) => E161.
+ by rewrite E161 leaf_point_value_161 /initial_other_root /initial_root; simplify.
case (k = 162) => E162.
+ by rewrite E162 leaf_point_value_162 /initial_other_root /initial_root; simplify.
case (k = 163) => E163.
+ by rewrite E163 leaf_point_value_163 /initial_other_root /initial_root; simplify.
case (k = 164) => E164.
+ by rewrite E164 leaf_point_value_164 /initial_other_root /initial_root; simplify.
case (k = 165) => E165.
+ by rewrite E165 leaf_point_value_165 /initial_other_root /initial_root; simplify.
case (k = 166) => E166.
+ by rewrite E166 leaf_point_value_166 /initial_other_root /initial_root; simplify.
case (k = 167) => E167.
+ by rewrite E167 leaf_point_value_167 /initial_other_root /initial_root; simplify.
case (k = 168) => E168.
+ by rewrite E168 leaf_point_value_168 /initial_other_root /initial_root; simplify.
case (k = 169) => E169.
+ by rewrite E169 leaf_point_value_169 /initial_other_root /initial_root; simplify.
case (k = 170) => E170.
+ by rewrite E170 leaf_point_value_170 /initial_other_root /initial_root; simplify.
case (k = 171) => E171.
+ by rewrite E171 leaf_point_value_171 /initial_other_root /initial_root; simplify.
case (k = 172) => E172.
+ by rewrite E172 leaf_point_value_172 /initial_other_root /initial_root; simplify.
case (k = 173) => E173.
+ by rewrite E173 leaf_point_value_173 /initial_other_root /initial_root; simplify.
case (k = 174) => E174.
+ by rewrite E174 leaf_point_value_174 /initial_other_root /initial_root; simplify.
case (k = 175) => E175.
+ by rewrite E175 leaf_point_value_175 /initial_other_root /initial_root; simplify.
case (k = 176) => E176.
+ by rewrite E176 leaf_point_value_176 /initial_other_root /initial_root; simplify.
case (k = 177) => E177.
+ by rewrite E177 leaf_point_value_177 /initial_other_root /initial_root; simplify.
case (k = 178) => E178.
+ by rewrite E178 leaf_point_value_178 /initial_other_root /initial_root; simplify.
case (k = 179) => E179.
+ by rewrite E179 leaf_point_value_179 /initial_other_root /initial_root; simplify.
case (k = 180) => E180.
+ by rewrite E180 leaf_point_value_180 /initial_other_root /initial_root; simplify.
case (k = 181) => E181.
+ by rewrite E181 leaf_point_value_181 /initial_other_root /initial_root; simplify.
case (k = 182) => E182.
+ by rewrite E182 leaf_point_value_182 /initial_other_root /initial_root; simplify.
case (k = 183) => E183.
+ by rewrite E183 leaf_point_value_183 /initial_other_root /initial_root; simplify.
case (k = 184) => E184.
+ by rewrite E184 leaf_point_value_184 /initial_other_root /initial_root; simplify.
case (k = 185) => E185.
+ by rewrite E185 leaf_point_value_185 /initial_other_root /initial_root; simplify.
case (k = 186) => E186.
+ by rewrite E186 leaf_point_value_186 /initial_other_root /initial_root; simplify.
case (k = 187) => E187.
+ by rewrite E187 leaf_point_value_187 /initial_other_root /initial_root; simplify.
case (k = 188) => E188.
+ by rewrite E188 leaf_point_value_188 /initial_other_root /initial_root; simplify.
case (k = 189) => E189.
+ by rewrite E189 leaf_point_value_189 /initial_other_root /initial_root; simplify.
case (k = 190) => E190.
+ by rewrite E190 leaf_point_value_190 /initial_other_root /initial_root; simplify.
have -> : k = 191 by smt().
by rewrite leaf_point_value_191 /initial_other_root /initial_root; simplify.
qed.
