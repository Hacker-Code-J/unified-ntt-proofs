(* Generated independent mathematical evaluation points. *)
require import AllCore IntDiv Ring HAETAEFullView.

op evaluation_point (k:int) : int =
  426^(2*reverse8 k+1) %% 64513.

lemma evaluation_point_value_0 :
  evaluation_point 0 = 426.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_1 :
  evaluation_point 1 = 64087.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_2 :
  evaluation_point 2 = 27092.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_3 :
  evaluation_point 3 = 37421.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_4 :
  evaluation_point 4 = 42800.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_5 :
  evaluation_point 5 = 21713.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_6 :
  evaluation_point 6 = 25397.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_7 :
  evaluation_point 7 = 39116.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_8 :
  evaluation_point 8 = 9780.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_9 :
  evaluation_point 9 = 54733.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_10 :
  evaluation_point 10 = 39537.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_11 :
  evaluation_point 11 = 24976.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_12 :
  evaluation_point 12 = 48516.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_13 :
  evaluation_point 13 = 15997.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_14 :
  evaluation_point 14 = 26974.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_15 :
  evaluation_point 15 = 37539.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_16 :
  evaluation_point 16 = 28092.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_17 :
  evaluation_point 17 = 36421.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_18 :
  evaluation_point 18 = 63776.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_19 :
  evaluation_point 19 = 737.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_20 :
  evaluation_point 20 = 50147.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_21 :
  evaluation_point 21 = 14366.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_22 :
  evaluation_point 22 = 30144.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_23 :
  evaluation_point 23 = 34369.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_24 :
  evaluation_point 24 = 37053.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_25 :
  evaluation_point 25 = 27460.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_26 :
  evaluation_point 26 = 33055.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_27 :
  evaluation_point 27 = 31458.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_28 :
  evaluation_point 28 = 30008.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_29 :
  evaluation_point 29 = 34505.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_30 :
  evaluation_point 30 = 27827.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_31 :
  evaluation_point 31 = 36686.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_32 :
  evaluation_point 32 = 51891.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_33 :
  evaluation_point 33 = 12622.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_34 :
  evaluation_point 34 = 1732.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_35 :
  evaluation_point 35 = 62781.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_36 :
  evaluation_point 36 = 42427.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_37 :
  evaluation_point 37 = 22086.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_38 :
  evaluation_point 38 = 42867.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_39 :
  evaluation_point 39 = 21646.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_40 :
  evaluation_point 40 = 50965.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_41 :
  evaluation_point 41 = 13548.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_42 :
  evaluation_point 42 = 7052.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_43 :
  evaluation_point 43 = 57461.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_44 :
  evaluation_point 44 = 51765.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_45 :
  evaluation_point 45 = 12748.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_46 :
  evaluation_point 46 = 45511.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_47 :
  evaluation_point 47 = 19002.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_48 :
  evaluation_point 48 = 9054.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_49 :
  evaluation_point 49 = 55459.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_50 :
  evaluation_point 50 = 6087.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_51 :
  evaluation_point 51 = 58426.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_52 :
  evaluation_point 52 = 62804.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_53 :
  evaluation_point 53 = 1709.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_54 :
  evaluation_point 54 = 5499.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_55 :
  evaluation_point 55 = 59014.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_56 :
  evaluation_point 56 = 7960.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_57 :
  evaluation_point 57 = 56553.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_58 :
  evaluation_point 58 = 5266.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_59 :
  evaluation_point 59 = 59247.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_60 :
  evaluation_point 60 = 3471.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_61 :
  evaluation_point 61 = 61042.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_62 :
  evaluation_point 62 = 33564.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_63 :
  evaluation_point 63 = 30949.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_64 :
  evaluation_point 64 = 35250.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_65 :
  evaluation_point 65 = 29263.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_66 :
  evaluation_point 66 = 37422.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_67 :
  evaluation_point 67 = 27091.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_68 :
  evaluation_point 68 = 1512.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_69 :
  evaluation_point 69 = 63001.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_70 :
  evaluation_point 70 = 55269.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_71 :
  evaluation_point 71 = 9244.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_72 :
  evaluation_point 72 = 41465.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_73 :
  evaluation_point 73 = 23048.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_74 :
  evaluation_point 74 = 42263.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_75 :
  evaluation_point 75 = 22250.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_76 :
  evaluation_point 76 = 10179.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_77 :
  evaluation_point 77 = 54334.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_78 :
  evaluation_point 78 = 62186.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_79 :
  evaluation_point 79 = 2327.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_80 :
  evaluation_point 80 = 32031.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_81 :
  evaluation_point 81 = 32482.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_82 :
  evaluation_point 82 = 45326.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_83 :
  evaluation_point 83 = 19187.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_84 :
  evaluation_point 84 = 2483.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_85 :
  evaluation_point 85 = 62030.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_86 :
  evaluation_point 86 = 57354.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_87 :
  evaluation_point 87 = 7159.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_88 :
  evaluation_point 88 = 4818.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_89 :
  evaluation_point 89 = 59695.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_90 :
  evaluation_point 90 = 40177.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_91 :
  evaluation_point 91 = 24336.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_92 :
  evaluation_point 92 = 22476.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_93 :
  evaluation_point 93 = 42037.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_94 :
  evaluation_point 94 = 42814.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_95 :
  evaluation_point 95 = 21699.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_96 :
  evaluation_point 96 = 32305.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_97 :
  evaluation_point 97 = 32208.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_98 :
  evaluation_point 98 = 11565.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_99 :
  evaluation_point 99 = 52948.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_100 :
  evaluation_point 100 = 41521.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_101 :
  evaluation_point 101 = 22992.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_102 :
  evaluation_point 102 = 44310.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_103 :
  evaluation_point 103 = 20203.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_104 :
  evaluation_point 104 = 32007.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_105 :
  evaluation_point 105 = 32506.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_106 :
  evaluation_point 106 = 62881.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_107 :
  evaluation_point 107 = 1632.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_108 :
  evaluation_point 108 = 1889.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_109 :
  evaluation_point 109 = 62624.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_110 :
  evaluation_point 110 = 24121.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_111 :
  evaluation_point 111 = 40392.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_112 :
  evaluation_point 112 = 1381.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_113 :
  evaluation_point 113 = 63132.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_114 :
  evaluation_point 114 = 19376.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_115 :
  evaluation_point 115 = 45137.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_116 :
  evaluation_point 116 = 50308.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_117 :
  evaluation_point 117 = 14205.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_118 :
  evaluation_point 118 = 27965.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_119 :
  evaluation_point 119 = 36548.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_120 :
  evaluation_point 120 = 3537.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_121 :
  evaluation_point 121 = 60976.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_122 :
  evaluation_point 122 = 1416.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_123 :
  evaluation_point 123 = 63097.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_124 :
  evaluation_point 124 = 39156.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_125 :
  evaluation_point 125 = 25357.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_126 :
  evaluation_point 126 = 35046.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_127 :
  evaluation_point 127 = 29467.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_128 :
  evaluation_point 128 = 22202.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_129 :
  evaluation_point 129 = 42311.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_130 :
  evaluation_point 130 = 12062.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_131 :
  evaluation_point 131 = 52451.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_132 :
  evaluation_point 132 = 1139.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_133 :
  evaluation_point 133 = 63374.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_134 :
  evaluation_point 134 = 8226.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_135 :
  evaluation_point 135 = 56287.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_136 :
  evaluation_point 136 = 18137.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_137 :
  evaluation_point 137 = 46376.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_138 :
  evaluation_point 138 = 9778.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_139 :
  evaluation_point 139 = 54735.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_140 :
  evaluation_point 140 = 13428.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_141 :
  evaluation_point 141 = 51085.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_142 :
  evaluation_point 142 = 16210.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_143 :
  evaluation_point 143 = 48303.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_144 :
  evaluation_point 144 = 12993.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_145 :
  evaluation_point 145 = 51520.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_146 :
  evaluation_point 146 = 52150.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_147 :
  evaluation_point 147 = 12363.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_148 :
  evaluation_point 148 = 15140.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_149 :
  evaluation_point 149 = 49373.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_150 :
  evaluation_point 150 = 32709.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_151 :
  evaluation_point 151 = 31804.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_152 :
  evaluation_point 152 = 40238.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_153 :
  evaluation_point 153 = 24275.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_154 :
  evaluation_point 154 = 12388.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_155 :
  evaluation_point 155 = 52125.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_156 :
  evaluation_point 156 = 60452.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_157 :
  evaluation_point 157 = 4061.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_158 :
  evaluation_point 158 = 48551.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_159 :
  evaluation_point 159 = 15962.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_160 :
  evaluation_point 160 = 8506.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_161 :
  evaluation_point 161 = 56007.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_162 :
  evaluation_point 162 = 9096.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_163 :
  evaluation_point 163 = 55417.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_164 :
  evaluation_point 164 = 49241.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_165 :
  evaluation_point 165 = 15272.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_166 :
  evaluation_point 166 = 31587.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_167 :
  evaluation_point 167 = 32926.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_168 :
  evaluation_point 168 = 18095.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_169 :
  evaluation_point 169 = 46418.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_170 :
  evaluation_point 170 = 24371.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_171 :
  evaluation_point 171 = 40142.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_172 :
  evaluation_point 172 = 44645.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_173 :
  evaluation_point 173 = 19868.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_174 :
  evaluation_point 174 = 6437.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_175 :
  evaluation_point 175 = 58076.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_176 :
  evaluation_point 176 = 2107.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_177 :
  evaluation_point 177 = 62406.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_178 :
  evaluation_point 178 = 52826.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_179 :
  evaluation_point 179 = 11687.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_180 :
  evaluation_point 180 = 36020.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_181 :
  evaluation_point 181 = 28493.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_182 :
  evaluation_point 182 = 49440.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_183 :
  evaluation_point 183 = 15073.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_184 :
  evaluation_point 184 = 38377.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_185 :
  evaluation_point 185 = 26136.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_186 :
  evaluation_point 186 = 21547.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_187 :
  evaluation_point 187 = 42966.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_188 :
  evaluation_point 188 = 62777.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_189 :
  evaluation_point 189 = 1736.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_190 :
  evaluation_point 190 = 1056.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_191 :
  evaluation_point 191 = 63457.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_192 :
  evaluation_point 192 = 48946.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_193 :
  evaluation_point 193 = 15567.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_194 :
  evaluation_point 194 = 40388.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_195 :
  evaluation_point 195 = 24125.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_196 :
  evaluation_point 196 = 17923.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_197 :
  evaluation_point 197 = 46590.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_198 :
  evaluation_point 198 = 31908.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_199 :
  evaluation_point 199 = 32605.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_200 :
  evaluation_point 200 = 41507.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_201 :
  evaluation_point 201 = 23006.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_202 :
  evaluation_point 202 = 27670.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_203 :
  evaluation_point 203 = 36843.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_204 :
  evaluation_point 204 = 43475.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_205 :
  evaluation_point 205 = 21038.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_206 :
  evaluation_point 206 = 7446.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_207 :
  evaluation_point 207 = 57067.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_208 :
  evaluation_point 208 = 42917.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_209 :
  evaluation_point 209 = 21596.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_210 :
  evaluation_point 210 = 44650.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_211 :
  evaluation_point 211 = 19863.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_212 :
  evaluation_point 212 = 46116.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_213 :
  evaluation_point 213 = 18397.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_214 :
  evaluation_point 214 = 40623.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_215 :
  evaluation_point 215 = 23890.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_216 :
  evaluation_point 216 = 6679.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_217 :
  evaluation_point 217 = 57834.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_218 :
  evaluation_point 218 = 31018.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_219 :
  evaluation_point 219 = 33495.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_220 :
  evaluation_point 220 = 20151.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_221 :
  evaluation_point 221 = 44362.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_222 :
  evaluation_point 222 = 25796.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_223 :
  evaluation_point 223 = 38717.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_224 :
  evaluation_point 224 = 27818.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_225 :
  evaluation_point 225 = 36695.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_226 :
  evaluation_point 226 = 33024.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_227 :
  evaluation_point 227 = 31489.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_228 :
  evaluation_point 228 = 11109.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_229 :
  evaluation_point 229 = 53404.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_230 :
  evaluation_point 230 = 43188.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_231 :
  evaluation_point 231 = 21325.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_232 :
  evaluation_point 232 = 9864.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_233 :
  evaluation_point 233 = 54649.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_234 :
  evaluation_point 234 = 10351.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_235 :
  evaluation_point 235 = 54162.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_236 :
  evaluation_point 236 = 50595.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_237 :
  evaluation_point 237 = 13918.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_238 :
  evaluation_point 238 = 46520.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_239 :
  evaluation_point 239 = 17993.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_240 :
  evaluation_point 240 = 49864.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_241 :
  evaluation_point 241 = 14649.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_242 :
  evaluation_point 242 = 62424.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_243 :
  evaluation_point 243 = 2089.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_244 :
  evaluation_point 244 = 8387.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_245 :
  evaluation_point 245 = 56126.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_246 :
  evaluation_point 246 = 61195.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_247 :
  evaluation_point 247 = 3318.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_248 :
  evaluation_point 248 = 40775.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_249 :
  evaluation_point 249 = 23738.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_250 :
  evaluation_point 250 = 14737.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_251 :
  evaluation_point 251 = 49776.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_252 :
  evaluation_point 252 = 25358.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_253 :
  evaluation_point 253 = 39155.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_254 :
  evaluation_point 254 = 58304.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.
lemma evaluation_point_value_255 :
  evaluation_point 255 = 6209.
proof. rewrite /evaluation_point /reverse8; by simplify. qed.

lemma evaluation_point_is_root (k:int) :
  0 <= k < 256 => evaluation_point k ^ 256 %% 64513 = 64512.
proof.
move=> Hk.
case (k = 0) => E0.
+ by rewrite E0 evaluation_point_value_0; simplify.
case (k = 1) => E1.
+ by rewrite E1 evaluation_point_value_1; simplify.
case (k = 2) => E2.
+ by rewrite E2 evaluation_point_value_2; simplify.
case (k = 3) => E3.
+ by rewrite E3 evaluation_point_value_3; simplify.
case (k = 4) => E4.
+ by rewrite E4 evaluation_point_value_4; simplify.
case (k = 5) => E5.
+ by rewrite E5 evaluation_point_value_5; simplify.
case (k = 6) => E6.
+ by rewrite E6 evaluation_point_value_6; simplify.
case (k = 7) => E7.
+ by rewrite E7 evaluation_point_value_7; simplify.
case (k = 8) => E8.
+ by rewrite E8 evaluation_point_value_8; simplify.
case (k = 9) => E9.
+ by rewrite E9 evaluation_point_value_9; simplify.
case (k = 10) => E10.
+ by rewrite E10 evaluation_point_value_10; simplify.
case (k = 11) => E11.
+ by rewrite E11 evaluation_point_value_11; simplify.
case (k = 12) => E12.
+ by rewrite E12 evaluation_point_value_12; simplify.
case (k = 13) => E13.
+ by rewrite E13 evaluation_point_value_13; simplify.
case (k = 14) => E14.
+ by rewrite E14 evaluation_point_value_14; simplify.
case (k = 15) => E15.
+ by rewrite E15 evaluation_point_value_15; simplify.
case (k = 16) => E16.
+ by rewrite E16 evaluation_point_value_16; simplify.
case (k = 17) => E17.
+ by rewrite E17 evaluation_point_value_17; simplify.
case (k = 18) => E18.
+ by rewrite E18 evaluation_point_value_18; simplify.
case (k = 19) => E19.
+ by rewrite E19 evaluation_point_value_19; simplify.
case (k = 20) => E20.
+ by rewrite E20 evaluation_point_value_20; simplify.
case (k = 21) => E21.
+ by rewrite E21 evaluation_point_value_21; simplify.
case (k = 22) => E22.
+ by rewrite E22 evaluation_point_value_22; simplify.
case (k = 23) => E23.
+ by rewrite E23 evaluation_point_value_23; simplify.
case (k = 24) => E24.
+ by rewrite E24 evaluation_point_value_24; simplify.
case (k = 25) => E25.
+ by rewrite E25 evaluation_point_value_25; simplify.
case (k = 26) => E26.
+ by rewrite E26 evaluation_point_value_26; simplify.
case (k = 27) => E27.
+ by rewrite E27 evaluation_point_value_27; simplify.
case (k = 28) => E28.
+ by rewrite E28 evaluation_point_value_28; simplify.
case (k = 29) => E29.
+ by rewrite E29 evaluation_point_value_29; simplify.
case (k = 30) => E30.
+ by rewrite E30 evaluation_point_value_30; simplify.
case (k = 31) => E31.
+ by rewrite E31 evaluation_point_value_31; simplify.
case (k = 32) => E32.
+ by rewrite E32 evaluation_point_value_32; simplify.
case (k = 33) => E33.
+ by rewrite E33 evaluation_point_value_33; simplify.
case (k = 34) => E34.
+ by rewrite E34 evaluation_point_value_34; simplify.
case (k = 35) => E35.
+ by rewrite E35 evaluation_point_value_35; simplify.
case (k = 36) => E36.
+ by rewrite E36 evaluation_point_value_36; simplify.
case (k = 37) => E37.
+ by rewrite E37 evaluation_point_value_37; simplify.
case (k = 38) => E38.
+ by rewrite E38 evaluation_point_value_38; simplify.
case (k = 39) => E39.
+ by rewrite E39 evaluation_point_value_39; simplify.
case (k = 40) => E40.
+ by rewrite E40 evaluation_point_value_40; simplify.
case (k = 41) => E41.
+ by rewrite E41 evaluation_point_value_41; simplify.
case (k = 42) => E42.
+ by rewrite E42 evaluation_point_value_42; simplify.
case (k = 43) => E43.
+ by rewrite E43 evaluation_point_value_43; simplify.
case (k = 44) => E44.
+ by rewrite E44 evaluation_point_value_44; simplify.
case (k = 45) => E45.
+ by rewrite E45 evaluation_point_value_45; simplify.
case (k = 46) => E46.
+ by rewrite E46 evaluation_point_value_46; simplify.
case (k = 47) => E47.
+ by rewrite E47 evaluation_point_value_47; simplify.
case (k = 48) => E48.
+ by rewrite E48 evaluation_point_value_48; simplify.
case (k = 49) => E49.
+ by rewrite E49 evaluation_point_value_49; simplify.
case (k = 50) => E50.
+ by rewrite E50 evaluation_point_value_50; simplify.
case (k = 51) => E51.
+ by rewrite E51 evaluation_point_value_51; simplify.
case (k = 52) => E52.
+ by rewrite E52 evaluation_point_value_52; simplify.
case (k = 53) => E53.
+ by rewrite E53 evaluation_point_value_53; simplify.
case (k = 54) => E54.
+ by rewrite E54 evaluation_point_value_54; simplify.
case (k = 55) => E55.
+ by rewrite E55 evaluation_point_value_55; simplify.
case (k = 56) => E56.
+ by rewrite E56 evaluation_point_value_56; simplify.
case (k = 57) => E57.
+ by rewrite E57 evaluation_point_value_57; simplify.
case (k = 58) => E58.
+ by rewrite E58 evaluation_point_value_58; simplify.
case (k = 59) => E59.
+ by rewrite E59 evaluation_point_value_59; simplify.
case (k = 60) => E60.
+ by rewrite E60 evaluation_point_value_60; simplify.
case (k = 61) => E61.
+ by rewrite E61 evaluation_point_value_61; simplify.
case (k = 62) => E62.
+ by rewrite E62 evaluation_point_value_62; simplify.
case (k = 63) => E63.
+ by rewrite E63 evaluation_point_value_63; simplify.
case (k = 64) => E64.
+ by rewrite E64 evaluation_point_value_64; simplify.
case (k = 65) => E65.
+ by rewrite E65 evaluation_point_value_65; simplify.
case (k = 66) => E66.
+ by rewrite E66 evaluation_point_value_66; simplify.
case (k = 67) => E67.
+ by rewrite E67 evaluation_point_value_67; simplify.
case (k = 68) => E68.
+ by rewrite E68 evaluation_point_value_68; simplify.
case (k = 69) => E69.
+ by rewrite E69 evaluation_point_value_69; simplify.
case (k = 70) => E70.
+ by rewrite E70 evaluation_point_value_70; simplify.
case (k = 71) => E71.
+ by rewrite E71 evaluation_point_value_71; simplify.
case (k = 72) => E72.
+ by rewrite E72 evaluation_point_value_72; simplify.
case (k = 73) => E73.
+ by rewrite E73 evaluation_point_value_73; simplify.
case (k = 74) => E74.
+ by rewrite E74 evaluation_point_value_74; simplify.
case (k = 75) => E75.
+ by rewrite E75 evaluation_point_value_75; simplify.
case (k = 76) => E76.
+ by rewrite E76 evaluation_point_value_76; simplify.
case (k = 77) => E77.
+ by rewrite E77 evaluation_point_value_77; simplify.
case (k = 78) => E78.
+ by rewrite E78 evaluation_point_value_78; simplify.
case (k = 79) => E79.
+ by rewrite E79 evaluation_point_value_79; simplify.
case (k = 80) => E80.
+ by rewrite E80 evaluation_point_value_80; simplify.
case (k = 81) => E81.
+ by rewrite E81 evaluation_point_value_81; simplify.
case (k = 82) => E82.
+ by rewrite E82 evaluation_point_value_82; simplify.
case (k = 83) => E83.
+ by rewrite E83 evaluation_point_value_83; simplify.
case (k = 84) => E84.
+ by rewrite E84 evaluation_point_value_84; simplify.
case (k = 85) => E85.
+ by rewrite E85 evaluation_point_value_85; simplify.
case (k = 86) => E86.
+ by rewrite E86 evaluation_point_value_86; simplify.
case (k = 87) => E87.
+ by rewrite E87 evaluation_point_value_87; simplify.
case (k = 88) => E88.
+ by rewrite E88 evaluation_point_value_88; simplify.
case (k = 89) => E89.
+ by rewrite E89 evaluation_point_value_89; simplify.
case (k = 90) => E90.
+ by rewrite E90 evaluation_point_value_90; simplify.
case (k = 91) => E91.
+ by rewrite E91 evaluation_point_value_91; simplify.
case (k = 92) => E92.
+ by rewrite E92 evaluation_point_value_92; simplify.
case (k = 93) => E93.
+ by rewrite E93 evaluation_point_value_93; simplify.
case (k = 94) => E94.
+ by rewrite E94 evaluation_point_value_94; simplify.
case (k = 95) => E95.
+ by rewrite E95 evaluation_point_value_95; simplify.
case (k = 96) => E96.
+ by rewrite E96 evaluation_point_value_96; simplify.
case (k = 97) => E97.
+ by rewrite E97 evaluation_point_value_97; simplify.
case (k = 98) => E98.
+ by rewrite E98 evaluation_point_value_98; simplify.
case (k = 99) => E99.
+ by rewrite E99 evaluation_point_value_99; simplify.
case (k = 100) => E100.
+ by rewrite E100 evaluation_point_value_100; simplify.
case (k = 101) => E101.
+ by rewrite E101 evaluation_point_value_101; simplify.
case (k = 102) => E102.
+ by rewrite E102 evaluation_point_value_102; simplify.
case (k = 103) => E103.
+ by rewrite E103 evaluation_point_value_103; simplify.
case (k = 104) => E104.
+ by rewrite E104 evaluation_point_value_104; simplify.
case (k = 105) => E105.
+ by rewrite E105 evaluation_point_value_105; simplify.
case (k = 106) => E106.
+ by rewrite E106 evaluation_point_value_106; simplify.
case (k = 107) => E107.
+ by rewrite E107 evaluation_point_value_107; simplify.
case (k = 108) => E108.
+ by rewrite E108 evaluation_point_value_108; simplify.
case (k = 109) => E109.
+ by rewrite E109 evaluation_point_value_109; simplify.
case (k = 110) => E110.
+ by rewrite E110 evaluation_point_value_110; simplify.
case (k = 111) => E111.
+ by rewrite E111 evaluation_point_value_111; simplify.
case (k = 112) => E112.
+ by rewrite E112 evaluation_point_value_112; simplify.
case (k = 113) => E113.
+ by rewrite E113 evaluation_point_value_113; simplify.
case (k = 114) => E114.
+ by rewrite E114 evaluation_point_value_114; simplify.
case (k = 115) => E115.
+ by rewrite E115 evaluation_point_value_115; simplify.
case (k = 116) => E116.
+ by rewrite E116 evaluation_point_value_116; simplify.
case (k = 117) => E117.
+ by rewrite E117 evaluation_point_value_117; simplify.
case (k = 118) => E118.
+ by rewrite E118 evaluation_point_value_118; simplify.
case (k = 119) => E119.
+ by rewrite E119 evaluation_point_value_119; simplify.
case (k = 120) => E120.
+ by rewrite E120 evaluation_point_value_120; simplify.
case (k = 121) => E121.
+ by rewrite E121 evaluation_point_value_121; simplify.
case (k = 122) => E122.
+ by rewrite E122 evaluation_point_value_122; simplify.
case (k = 123) => E123.
+ by rewrite E123 evaluation_point_value_123; simplify.
case (k = 124) => E124.
+ by rewrite E124 evaluation_point_value_124; simplify.
case (k = 125) => E125.
+ by rewrite E125 evaluation_point_value_125; simplify.
case (k = 126) => E126.
+ by rewrite E126 evaluation_point_value_126; simplify.
case (k = 127) => E127.
+ by rewrite E127 evaluation_point_value_127; simplify.
case (k = 128) => E128.
+ by rewrite E128 evaluation_point_value_128; simplify.
case (k = 129) => E129.
+ by rewrite E129 evaluation_point_value_129; simplify.
case (k = 130) => E130.
+ by rewrite E130 evaluation_point_value_130; simplify.
case (k = 131) => E131.
+ by rewrite E131 evaluation_point_value_131; simplify.
case (k = 132) => E132.
+ by rewrite E132 evaluation_point_value_132; simplify.
case (k = 133) => E133.
+ by rewrite E133 evaluation_point_value_133; simplify.
case (k = 134) => E134.
+ by rewrite E134 evaluation_point_value_134; simplify.
case (k = 135) => E135.
+ by rewrite E135 evaluation_point_value_135; simplify.
case (k = 136) => E136.
+ by rewrite E136 evaluation_point_value_136; simplify.
case (k = 137) => E137.
+ by rewrite E137 evaluation_point_value_137; simplify.
case (k = 138) => E138.
+ by rewrite E138 evaluation_point_value_138; simplify.
case (k = 139) => E139.
+ by rewrite E139 evaluation_point_value_139; simplify.
case (k = 140) => E140.
+ by rewrite E140 evaluation_point_value_140; simplify.
case (k = 141) => E141.
+ by rewrite E141 evaluation_point_value_141; simplify.
case (k = 142) => E142.
+ by rewrite E142 evaluation_point_value_142; simplify.
case (k = 143) => E143.
+ by rewrite E143 evaluation_point_value_143; simplify.
case (k = 144) => E144.
+ by rewrite E144 evaluation_point_value_144; simplify.
case (k = 145) => E145.
+ by rewrite E145 evaluation_point_value_145; simplify.
case (k = 146) => E146.
+ by rewrite E146 evaluation_point_value_146; simplify.
case (k = 147) => E147.
+ by rewrite E147 evaluation_point_value_147; simplify.
case (k = 148) => E148.
+ by rewrite E148 evaluation_point_value_148; simplify.
case (k = 149) => E149.
+ by rewrite E149 evaluation_point_value_149; simplify.
case (k = 150) => E150.
+ by rewrite E150 evaluation_point_value_150; simplify.
case (k = 151) => E151.
+ by rewrite E151 evaluation_point_value_151; simplify.
case (k = 152) => E152.
+ by rewrite E152 evaluation_point_value_152; simplify.
case (k = 153) => E153.
+ by rewrite E153 evaluation_point_value_153; simplify.
case (k = 154) => E154.
+ by rewrite E154 evaluation_point_value_154; simplify.
case (k = 155) => E155.
+ by rewrite E155 evaluation_point_value_155; simplify.
case (k = 156) => E156.
+ by rewrite E156 evaluation_point_value_156; simplify.
case (k = 157) => E157.
+ by rewrite E157 evaluation_point_value_157; simplify.
case (k = 158) => E158.
+ by rewrite E158 evaluation_point_value_158; simplify.
case (k = 159) => E159.
+ by rewrite E159 evaluation_point_value_159; simplify.
case (k = 160) => E160.
+ by rewrite E160 evaluation_point_value_160; simplify.
case (k = 161) => E161.
+ by rewrite E161 evaluation_point_value_161; simplify.
case (k = 162) => E162.
+ by rewrite E162 evaluation_point_value_162; simplify.
case (k = 163) => E163.
+ by rewrite E163 evaluation_point_value_163; simplify.
case (k = 164) => E164.
+ by rewrite E164 evaluation_point_value_164; simplify.
case (k = 165) => E165.
+ by rewrite E165 evaluation_point_value_165; simplify.
case (k = 166) => E166.
+ by rewrite E166 evaluation_point_value_166; simplify.
case (k = 167) => E167.
+ by rewrite E167 evaluation_point_value_167; simplify.
case (k = 168) => E168.
+ by rewrite E168 evaluation_point_value_168; simplify.
case (k = 169) => E169.
+ by rewrite E169 evaluation_point_value_169; simplify.
case (k = 170) => E170.
+ by rewrite E170 evaluation_point_value_170; simplify.
case (k = 171) => E171.
+ by rewrite E171 evaluation_point_value_171; simplify.
case (k = 172) => E172.
+ by rewrite E172 evaluation_point_value_172; simplify.
case (k = 173) => E173.
+ by rewrite E173 evaluation_point_value_173; simplify.
case (k = 174) => E174.
+ by rewrite E174 evaluation_point_value_174; simplify.
case (k = 175) => E175.
+ by rewrite E175 evaluation_point_value_175; simplify.
case (k = 176) => E176.
+ by rewrite E176 evaluation_point_value_176; simplify.
case (k = 177) => E177.
+ by rewrite E177 evaluation_point_value_177; simplify.
case (k = 178) => E178.
+ by rewrite E178 evaluation_point_value_178; simplify.
case (k = 179) => E179.
+ by rewrite E179 evaluation_point_value_179; simplify.
case (k = 180) => E180.
+ by rewrite E180 evaluation_point_value_180; simplify.
case (k = 181) => E181.
+ by rewrite E181 evaluation_point_value_181; simplify.
case (k = 182) => E182.
+ by rewrite E182 evaluation_point_value_182; simplify.
case (k = 183) => E183.
+ by rewrite E183 evaluation_point_value_183; simplify.
case (k = 184) => E184.
+ by rewrite E184 evaluation_point_value_184; simplify.
case (k = 185) => E185.
+ by rewrite E185 evaluation_point_value_185; simplify.
case (k = 186) => E186.
+ by rewrite E186 evaluation_point_value_186; simplify.
case (k = 187) => E187.
+ by rewrite E187 evaluation_point_value_187; simplify.
case (k = 188) => E188.
+ by rewrite E188 evaluation_point_value_188; simplify.
case (k = 189) => E189.
+ by rewrite E189 evaluation_point_value_189; simplify.
case (k = 190) => E190.
+ by rewrite E190 evaluation_point_value_190; simplify.
case (k = 191) => E191.
+ by rewrite E191 evaluation_point_value_191; simplify.
case (k = 192) => E192.
+ by rewrite E192 evaluation_point_value_192; simplify.
case (k = 193) => E193.
+ by rewrite E193 evaluation_point_value_193; simplify.
case (k = 194) => E194.
+ by rewrite E194 evaluation_point_value_194; simplify.
case (k = 195) => E195.
+ by rewrite E195 evaluation_point_value_195; simplify.
case (k = 196) => E196.
+ by rewrite E196 evaluation_point_value_196; simplify.
case (k = 197) => E197.
+ by rewrite E197 evaluation_point_value_197; simplify.
case (k = 198) => E198.
+ by rewrite E198 evaluation_point_value_198; simplify.
case (k = 199) => E199.
+ by rewrite E199 evaluation_point_value_199; simplify.
case (k = 200) => E200.
+ by rewrite E200 evaluation_point_value_200; simplify.
case (k = 201) => E201.
+ by rewrite E201 evaluation_point_value_201; simplify.
case (k = 202) => E202.
+ by rewrite E202 evaluation_point_value_202; simplify.
case (k = 203) => E203.
+ by rewrite E203 evaluation_point_value_203; simplify.
case (k = 204) => E204.
+ by rewrite E204 evaluation_point_value_204; simplify.
case (k = 205) => E205.
+ by rewrite E205 evaluation_point_value_205; simplify.
case (k = 206) => E206.
+ by rewrite E206 evaluation_point_value_206; simplify.
case (k = 207) => E207.
+ by rewrite E207 evaluation_point_value_207; simplify.
case (k = 208) => E208.
+ by rewrite E208 evaluation_point_value_208; simplify.
case (k = 209) => E209.
+ by rewrite E209 evaluation_point_value_209; simplify.
case (k = 210) => E210.
+ by rewrite E210 evaluation_point_value_210; simplify.
case (k = 211) => E211.
+ by rewrite E211 evaluation_point_value_211; simplify.
case (k = 212) => E212.
+ by rewrite E212 evaluation_point_value_212; simplify.
case (k = 213) => E213.
+ by rewrite E213 evaluation_point_value_213; simplify.
case (k = 214) => E214.
+ by rewrite E214 evaluation_point_value_214; simplify.
case (k = 215) => E215.
+ by rewrite E215 evaluation_point_value_215; simplify.
case (k = 216) => E216.
+ by rewrite E216 evaluation_point_value_216; simplify.
case (k = 217) => E217.
+ by rewrite E217 evaluation_point_value_217; simplify.
case (k = 218) => E218.
+ by rewrite E218 evaluation_point_value_218; simplify.
case (k = 219) => E219.
+ by rewrite E219 evaluation_point_value_219; simplify.
case (k = 220) => E220.
+ by rewrite E220 evaluation_point_value_220; simplify.
case (k = 221) => E221.
+ by rewrite E221 evaluation_point_value_221; simplify.
case (k = 222) => E222.
+ by rewrite E222 evaluation_point_value_222; simplify.
case (k = 223) => E223.
+ by rewrite E223 evaluation_point_value_223; simplify.
case (k = 224) => E224.
+ by rewrite E224 evaluation_point_value_224; simplify.
case (k = 225) => E225.
+ by rewrite E225 evaluation_point_value_225; simplify.
case (k = 226) => E226.
+ by rewrite E226 evaluation_point_value_226; simplify.
case (k = 227) => E227.
+ by rewrite E227 evaluation_point_value_227; simplify.
case (k = 228) => E228.
+ by rewrite E228 evaluation_point_value_228; simplify.
case (k = 229) => E229.
+ by rewrite E229 evaluation_point_value_229; simplify.
case (k = 230) => E230.
+ by rewrite E230 evaluation_point_value_230; simplify.
case (k = 231) => E231.
+ by rewrite E231 evaluation_point_value_231; simplify.
case (k = 232) => E232.
+ by rewrite E232 evaluation_point_value_232; simplify.
case (k = 233) => E233.
+ by rewrite E233 evaluation_point_value_233; simplify.
case (k = 234) => E234.
+ by rewrite E234 evaluation_point_value_234; simplify.
case (k = 235) => E235.
+ by rewrite E235 evaluation_point_value_235; simplify.
case (k = 236) => E236.
+ by rewrite E236 evaluation_point_value_236; simplify.
case (k = 237) => E237.
+ by rewrite E237 evaluation_point_value_237; simplify.
case (k = 238) => E238.
+ by rewrite E238 evaluation_point_value_238; simplify.
case (k = 239) => E239.
+ by rewrite E239 evaluation_point_value_239; simplify.
case (k = 240) => E240.
+ by rewrite E240 evaluation_point_value_240; simplify.
case (k = 241) => E241.
+ by rewrite E241 evaluation_point_value_241; simplify.
case (k = 242) => E242.
+ by rewrite E242 evaluation_point_value_242; simplify.
case (k = 243) => E243.
+ by rewrite E243 evaluation_point_value_243; simplify.
case (k = 244) => E244.
+ by rewrite E244 evaluation_point_value_244; simplify.
case (k = 245) => E245.
+ by rewrite E245 evaluation_point_value_245; simplify.
case (k = 246) => E246.
+ by rewrite E246 evaluation_point_value_246; simplify.
case (k = 247) => E247.
+ by rewrite E247 evaluation_point_value_247; simplify.
case (k = 248) => E248.
+ by rewrite E248 evaluation_point_value_248; simplify.
case (k = 249) => E249.
+ by rewrite E249 evaluation_point_value_249; simplify.
case (k = 250) => E250.
+ by rewrite E250 evaluation_point_value_250; simplify.
case (k = 251) => E251.
+ by rewrite E251 evaluation_point_value_251; simplify.
case (k = 252) => E252.
+ by rewrite E252 evaluation_point_value_252; simplify.
case (k = 253) => E253.
+ by rewrite E253 evaluation_point_value_253; simplify.
case (k = 254) => E254.
+ by rewrite E254 evaluation_point_value_254; simplify.
have -> : k = 255 by smt().
by rewrite evaluation_point_value_255; simplify.
qed.
