require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 PolynomialBlock StridedRemainder SplitTreeSemantics SourceTreePath.
require SourceComposition_MLDSA.
require MLDSAFullInstances0.
require MLDSAFullInstances1.
require MLDSAFullInstances2.
require MLDSAFullInstances3.
require MLDSAFullInstances4.
require MLDSAFullInstances5.
require MLDSAFullInstances6.
require MLDSAFullInstances7.
import Ring.IntID.

op observe = MLDSALayer.observe.

lemma stride_positive : 0<1. proof. done. qed.
lemma blocks_positive : 0<256. proof. done. qed.
lemma blocks_nonnegative : 0<=256. proof. done. qed.
lemma side_2_0 : 0<=0<2. proof. done. qed.
lemma side_2_1 : 0<=1<2. proof. done. qed.
lemma leaf_index_0 : 0<=0<256. proof. done. qed.
lemma leaf_index_1 : 0<=1<256. proof. done. qed.
lemma leaf_index_2 : 0<=2<256. proof. done. qed.
lemma leaf_index_3 : 0<=3<256. proof. done. qed.
lemma leaf_index_4 : 0<=4<256. proof. done. qed.
lemma leaf_index_5 : 0<=5<256. proof. done. qed.
lemma leaf_index_6 : 0<=6<256. proof. done. qed.
lemma leaf_index_7 : 0<=7<256. proof. done. qed.
lemma leaf_index_8 : 0<=8<256. proof. done. qed.
lemma leaf_index_9 : 0<=9<256. proof. done. qed.
lemma leaf_index_10 : 0<=10<256. proof. done. qed.
lemma leaf_index_11 : 0<=11<256. proof. done. qed.
lemma leaf_index_12 : 0<=12<256. proof. done. qed.
lemma leaf_index_13 : 0<=13<256. proof. done. qed.
lemma leaf_index_14 : 0<=14<256. proof. done. qed.
lemma leaf_index_15 : 0<=15<256. proof. done. qed.
lemma leaf_index_16 : 0<=16<256. proof. done. qed.
lemma leaf_index_17 : 0<=17<256. proof. done. qed.
lemma leaf_index_18 : 0<=18<256. proof. done. qed.
lemma leaf_index_19 : 0<=19<256. proof. done. qed.
lemma leaf_index_20 : 0<=20<256. proof. done. qed.
lemma leaf_index_21 : 0<=21<256. proof. done. qed.
lemma leaf_index_22 : 0<=22<256. proof. done. qed.
lemma leaf_index_23 : 0<=23<256. proof. done. qed.
lemma leaf_index_24 : 0<=24<256. proof. done. qed.
lemma leaf_index_25 : 0<=25<256. proof. done. qed.
lemma leaf_index_26 : 0<=26<256. proof. done. qed.
lemma leaf_index_27 : 0<=27<256. proof. done. qed.
lemma leaf_index_28 : 0<=28<256. proof. done. qed.
lemma leaf_index_29 : 0<=29<256. proof. done. qed.
lemma leaf_index_30 : 0<=30<256. proof. done. qed.
lemma leaf_index_31 : 0<=31<256. proof. done. qed.
lemma leaf_index_32 : 0<=32<256. proof. done. qed.
lemma leaf_index_33 : 0<=33<256. proof. done. qed.
lemma leaf_index_34 : 0<=34<256. proof. done. qed.
lemma leaf_index_35 : 0<=35<256. proof. done. qed.
lemma leaf_index_36 : 0<=36<256. proof. done. qed.
lemma leaf_index_37 : 0<=37<256. proof. done. qed.
lemma leaf_index_38 : 0<=38<256. proof. done. qed.
lemma leaf_index_39 : 0<=39<256. proof. done. qed.
lemma leaf_index_40 : 0<=40<256. proof. done. qed.
lemma leaf_index_41 : 0<=41<256. proof. done. qed.
lemma leaf_index_42 : 0<=42<256. proof. done. qed.
lemma leaf_index_43 : 0<=43<256. proof. done. qed.
lemma leaf_index_44 : 0<=44<256. proof. done. qed.
lemma leaf_index_45 : 0<=45<256. proof. done. qed.
lemma leaf_index_46 : 0<=46<256. proof. done. qed.
lemma leaf_index_47 : 0<=47<256. proof. done. qed.
lemma leaf_index_48 : 0<=48<256. proof. done. qed.
lemma leaf_index_49 : 0<=49<256. proof. done. qed.
lemma leaf_index_50 : 0<=50<256. proof. done. qed.
lemma leaf_index_51 : 0<=51<256. proof. done. qed.
lemma leaf_index_52 : 0<=52<256. proof. done. qed.
lemma leaf_index_53 : 0<=53<256. proof. done. qed.
lemma leaf_index_54 : 0<=54<256. proof. done. qed.
lemma leaf_index_55 : 0<=55<256. proof. done. qed.
lemma leaf_index_56 : 0<=56<256. proof. done. qed.
lemma leaf_index_57 : 0<=57<256. proof. done. qed.
lemma leaf_index_58 : 0<=58<256. proof. done. qed.
lemma leaf_index_59 : 0<=59<256. proof. done. qed.
lemma leaf_index_60 : 0<=60<256. proof. done. qed.
lemma leaf_index_61 : 0<=61<256. proof. done. qed.
lemma leaf_index_62 : 0<=62<256. proof. done. qed.
lemma leaf_index_63 : 0<=63<256. proof. done. qed.
lemma leaf_index_64 : 0<=64<256. proof. done. qed.
lemma leaf_index_65 : 0<=65<256. proof. done. qed.
lemma leaf_index_66 : 0<=66<256. proof. done. qed.
lemma leaf_index_67 : 0<=67<256. proof. done. qed.
lemma leaf_index_68 : 0<=68<256. proof. done. qed.
lemma leaf_index_69 : 0<=69<256. proof. done. qed.
lemma leaf_index_70 : 0<=70<256. proof. done. qed.
lemma leaf_index_71 : 0<=71<256. proof. done. qed.
lemma leaf_index_72 : 0<=72<256. proof. done. qed.
lemma leaf_index_73 : 0<=73<256. proof. done. qed.
lemma leaf_index_74 : 0<=74<256. proof. done. qed.
lemma leaf_index_75 : 0<=75<256. proof. done. qed.
lemma leaf_index_76 : 0<=76<256. proof. done. qed.
lemma leaf_index_77 : 0<=77<256. proof. done. qed.
lemma leaf_index_78 : 0<=78<256. proof. done. qed.
lemma leaf_index_79 : 0<=79<256. proof. done. qed.
lemma leaf_index_80 : 0<=80<256. proof. done. qed.
lemma leaf_index_81 : 0<=81<256. proof. done. qed.
lemma leaf_index_82 : 0<=82<256. proof. done. qed.
lemma leaf_index_83 : 0<=83<256. proof. done. qed.
lemma leaf_index_84 : 0<=84<256. proof. done. qed.
lemma leaf_index_85 : 0<=85<256. proof. done. qed.
lemma leaf_index_86 : 0<=86<256. proof. done. qed.
lemma leaf_index_87 : 0<=87<256. proof. done. qed.
lemma leaf_index_88 : 0<=88<256. proof. done. qed.
lemma leaf_index_89 : 0<=89<256. proof. done. qed.
lemma leaf_index_90 : 0<=90<256. proof. done. qed.
lemma leaf_index_91 : 0<=91<256. proof. done. qed.
lemma leaf_index_92 : 0<=92<256. proof. done. qed.
lemma leaf_index_93 : 0<=93<256. proof. done. qed.
lemma leaf_index_94 : 0<=94<256. proof. done. qed.
lemma leaf_index_95 : 0<=95<256. proof. done. qed.
lemma leaf_index_96 : 0<=96<256. proof. done. qed.
lemma leaf_index_97 : 0<=97<256. proof. done. qed.
lemma leaf_index_98 : 0<=98<256. proof. done. qed.
lemma leaf_index_99 : 0<=99<256. proof. done. qed.
lemma leaf_index_100 : 0<=100<256. proof. done. qed.
lemma leaf_index_101 : 0<=101<256. proof. done. qed.
lemma leaf_index_102 : 0<=102<256. proof. done. qed.
lemma leaf_index_103 : 0<=103<256. proof. done. qed.
lemma leaf_index_104 : 0<=104<256. proof. done. qed.
lemma leaf_index_105 : 0<=105<256. proof. done. qed.
lemma leaf_index_106 : 0<=106<256. proof. done. qed.
lemma leaf_index_107 : 0<=107<256. proof. done. qed.
lemma leaf_index_108 : 0<=108<256. proof. done. qed.
lemma leaf_index_109 : 0<=109<256. proof. done. qed.
lemma leaf_index_110 : 0<=110<256. proof. done. qed.
lemma leaf_index_111 : 0<=111<256. proof. done. qed.
lemma leaf_index_112 : 0<=112<256. proof. done. qed.
lemma leaf_index_113 : 0<=113<256. proof. done. qed.
lemma leaf_index_114 : 0<=114<256. proof. done. qed.
lemma leaf_index_115 : 0<=115<256. proof. done. qed.
lemma leaf_index_116 : 0<=116<256. proof. done. qed.
lemma leaf_index_117 : 0<=117<256. proof. done. qed.
lemma leaf_index_118 : 0<=118<256. proof. done. qed.
lemma leaf_index_119 : 0<=119<256. proof. done. qed.
lemma leaf_index_120 : 0<=120<256. proof. done. qed.
lemma leaf_index_121 : 0<=121<256. proof. done. qed.
lemma leaf_index_122 : 0<=122<256. proof. done. qed.
lemma leaf_index_123 : 0<=123<256. proof. done. qed.
lemma leaf_index_124 : 0<=124<256. proof. done. qed.
lemma leaf_index_125 : 0<=125<256. proof. done. qed.
lemma leaf_index_126 : 0<=126<256. proof. done. qed.
lemma leaf_index_127 : 0<=127<256. proof. done. qed.
lemma leaf_index_128 : 0<=128<256. proof. done. qed.
lemma leaf_index_129 : 0<=129<256. proof. done. qed.
lemma leaf_index_130 : 0<=130<256. proof. done. qed.
lemma leaf_index_131 : 0<=131<256. proof. done. qed.
lemma leaf_index_132 : 0<=132<256. proof. done. qed.
lemma leaf_index_133 : 0<=133<256. proof. done. qed.
lemma leaf_index_134 : 0<=134<256. proof. done. qed.
lemma leaf_index_135 : 0<=135<256. proof. done. qed.
lemma leaf_index_136 : 0<=136<256. proof. done. qed.
lemma leaf_index_137 : 0<=137<256. proof. done. qed.
lemma leaf_index_138 : 0<=138<256. proof. done. qed.
lemma leaf_index_139 : 0<=139<256. proof. done. qed.
lemma leaf_index_140 : 0<=140<256. proof. done. qed.
lemma leaf_index_141 : 0<=141<256. proof. done. qed.
lemma leaf_index_142 : 0<=142<256. proof. done. qed.
lemma leaf_index_143 : 0<=143<256. proof. done. qed.
lemma leaf_index_144 : 0<=144<256. proof. done. qed.
lemma leaf_index_145 : 0<=145<256. proof. done. qed.
lemma leaf_index_146 : 0<=146<256. proof. done. qed.
lemma leaf_index_147 : 0<=147<256. proof. done. qed.
lemma leaf_index_148 : 0<=148<256. proof. done. qed.
lemma leaf_index_149 : 0<=149<256. proof. done. qed.
lemma leaf_index_150 : 0<=150<256. proof. done. qed.
lemma leaf_index_151 : 0<=151<256. proof. done. qed.
lemma leaf_index_152 : 0<=152<256. proof. done. qed.
lemma leaf_index_153 : 0<=153<256. proof. done. qed.
lemma leaf_index_154 : 0<=154<256. proof. done. qed.
lemma leaf_index_155 : 0<=155<256. proof. done. qed.
lemma leaf_index_156 : 0<=156<256. proof. done. qed.
lemma leaf_index_157 : 0<=157<256. proof. done. qed.
lemma leaf_index_158 : 0<=158<256. proof. done. qed.
lemma leaf_index_159 : 0<=159<256. proof. done. qed.
lemma leaf_index_160 : 0<=160<256. proof. done. qed.
lemma leaf_index_161 : 0<=161<256. proof. done. qed.
lemma leaf_index_162 : 0<=162<256. proof. done. qed.
lemma leaf_index_163 : 0<=163<256. proof. done. qed.
lemma leaf_index_164 : 0<=164<256. proof. done. qed.
lemma leaf_index_165 : 0<=165<256. proof. done. qed.
lemma leaf_index_166 : 0<=166<256. proof. done. qed.
lemma leaf_index_167 : 0<=167<256. proof. done. qed.
lemma leaf_index_168 : 0<=168<256. proof. done. qed.
lemma leaf_index_169 : 0<=169<256. proof. done. qed.
lemma leaf_index_170 : 0<=170<256. proof. done. qed.
lemma leaf_index_171 : 0<=171<256. proof. done. qed.
lemma leaf_index_172 : 0<=172<256. proof. done. qed.
lemma leaf_index_173 : 0<=173<256. proof. done. qed.
lemma leaf_index_174 : 0<=174<256. proof. done. qed.
lemma leaf_index_175 : 0<=175<256. proof. done. qed.
lemma leaf_index_176 : 0<=176<256. proof. done. qed.
lemma leaf_index_177 : 0<=177<256. proof. done. qed.
lemma leaf_index_178 : 0<=178<256. proof. done. qed.
lemma leaf_index_179 : 0<=179<256. proof. done. qed.
lemma leaf_index_180 : 0<=180<256. proof. done. qed.
lemma leaf_index_181 : 0<=181<256. proof. done. qed.
lemma leaf_index_182 : 0<=182<256. proof. done. qed.
lemma leaf_index_183 : 0<=183<256. proof. done. qed.
lemma leaf_index_184 : 0<=184<256. proof. done. qed.
lemma leaf_index_185 : 0<=185<256. proof. done. qed.
lemma leaf_index_186 : 0<=186<256. proof. done. qed.
lemma leaf_index_187 : 0<=187<256. proof. done. qed.
lemma leaf_index_188 : 0<=188<256. proof. done. qed.
lemma leaf_index_189 : 0<=189<256. proof. done. qed.
lemma leaf_index_190 : 0<=190<256. proof. done. qed.
lemma leaf_index_191 : 0<=191<256. proof. done. qed.
lemma leaf_index_192 : 0<=192<256. proof. done. qed.
lemma leaf_index_193 : 0<=193<256. proof. done. qed.
lemma leaf_index_194 : 0<=194<256. proof. done. qed.
lemma leaf_index_195 : 0<=195<256. proof. done. qed.
lemma leaf_index_196 : 0<=196<256. proof. done. qed.
lemma leaf_index_197 : 0<=197<256. proof. done. qed.
lemma leaf_index_198 : 0<=198<256. proof. done. qed.
lemma leaf_index_199 : 0<=199<256. proof. done. qed.
lemma leaf_index_200 : 0<=200<256. proof. done. qed.
lemma leaf_index_201 : 0<=201<256. proof. done. qed.
lemma leaf_index_202 : 0<=202<256. proof. done. qed.
lemma leaf_index_203 : 0<=203<256. proof. done. qed.
lemma leaf_index_204 : 0<=204<256. proof. done. qed.
lemma leaf_index_205 : 0<=205<256. proof. done. qed.
lemma leaf_index_206 : 0<=206<256. proof. done. qed.
lemma leaf_index_207 : 0<=207<256. proof. done. qed.
lemma leaf_index_208 : 0<=208<256. proof. done. qed.
lemma leaf_index_209 : 0<=209<256. proof. done. qed.
lemma leaf_index_210 : 0<=210<256. proof. done. qed.
lemma leaf_index_211 : 0<=211<256. proof. done. qed.
lemma leaf_index_212 : 0<=212<256. proof. done. qed.
lemma leaf_index_213 : 0<=213<256. proof. done. qed.
lemma leaf_index_214 : 0<=214<256. proof. done. qed.
lemma leaf_index_215 : 0<=215<256. proof. done. qed.
lemma leaf_index_216 : 0<=216<256. proof. done. qed.
lemma leaf_index_217 : 0<=217<256. proof. done. qed.
lemma leaf_index_218 : 0<=218<256. proof. done. qed.
lemma leaf_index_219 : 0<=219<256. proof. done. qed.
lemma leaf_index_220 : 0<=220<256. proof. done. qed.
lemma leaf_index_221 : 0<=221<256. proof. done. qed.
lemma leaf_index_222 : 0<=222<256. proof. done. qed.
lemma leaf_index_223 : 0<=223<256. proof. done. qed.
lemma leaf_index_224 : 0<=224<256. proof. done. qed.
lemma leaf_index_225 : 0<=225<256. proof. done. qed.
lemma leaf_index_226 : 0<=226<256. proof. done. qed.
lemma leaf_index_227 : 0<=227<256. proof. done. qed.
lemma leaf_index_228 : 0<=228<256. proof. done. qed.
lemma leaf_index_229 : 0<=229<256. proof. done. qed.
lemma leaf_index_230 : 0<=230<256. proof. done. qed.
lemma leaf_index_231 : 0<=231<256. proof. done. qed.
lemma leaf_index_232 : 0<=232<256. proof. done. qed.
lemma leaf_index_233 : 0<=233<256. proof. done. qed.
lemma leaf_index_234 : 0<=234<256. proof. done. qed.
lemma leaf_index_235 : 0<=235<256. proof. done. qed.
lemma leaf_index_236 : 0<=236<256. proof. done. qed.
lemma leaf_index_237 : 0<=237<256. proof. done. qed.
lemma leaf_index_238 : 0<=238<256. proof. done. qed.
lemma leaf_index_239 : 0<=239<256. proof. done. qed.
lemma leaf_index_240 : 0<=240<256. proof. done. qed.
lemma leaf_index_241 : 0<=241<256. proof. done. qed.
lemma leaf_index_242 : 0<=242<256. proof. done. qed.
lemma leaf_index_243 : 0<=243<256. proof. done. qed.
lemma leaf_index_244 : 0<=244<256. proof. done. qed.
lemma leaf_index_245 : 0<=245<256. proof. done. qed.
lemma leaf_index_246 : 0<=246<256. proof. done. qed.
lemma leaf_index_247 : 0<=247<256. proof. done. qed.
lemma leaf_index_248 : 0<=248<256. proof. done. qed.
lemma leaf_index_249 : 0<=249<256. proof. done. qed.
lemma leaf_index_250 : 0<=250<256. proof. done. qed.
lemma leaf_index_251 : 0<=251<256. proof. done. qed.
lemma leaf_index_252 : 0<=252<256. proof. done. qed.
lemma leaf_index_253 : 0<=253<256. proof. done. qed.
lemma leaf_index_254 : 0<=254<256. proof. done. qed.
lemma leaf_index_255 : 0<=255<256. proof. done. qed.
lemma half_positive_0 : 0<128. proof. done. qed.
lemma width_stride_0 : 128=1*128. proof. done. qed.
lemma parent_0_0 : 0<=0<1. proof. done. qed.
op root_0 (b side:int) = if side=0 then MLDSALayer.roots (-1) b else -(MLDSALayer.roots (-1) b).
lemma edge_0 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances0.Layer0.Shared.stage ap out 128 1 (MLDSALayer.roots (-1)) => 0<=b<1 => 0<=side<2 => root_0 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 128 (2*128*b) (2*128*b+side*128) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<128 =>
  observe out (2*128*b+j) %% 8380417 =
    (observe ap (2*128*b+j)+(MLDSALayer.roots (-1) b)*observe ap (2*128*b+128+j)) %% 8380417 /\
  observe out (2*128*b+128+j) %% 8380417 =
    (observe ap (2*128*b+j)-(MLDSALayer.roots (-1) b)*observe ap (2*128*b+128+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*128*b+j)+(MLDSALayer.roots (-1) b)*observe ap (2*128*b+128+j) =
      observe ap (2*128*b+j)+observe ap (2*128*b+128+j)*(MLDSALayer.roots (-1) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*128*b+j)-(MLDSALayer.roots (-1) b)*observe ap (2*128*b+128+j) =
    observe ap (2*128*b+j)-observe ap (2*128*b+128+j)*(MLDSALayer.roots (-1) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 128 (2*128*b) (MLDSALayer.roots (-1) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 128 (2*128*b) (2*128*b+side*128)
  (root_0 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_0_0_0 :
  root_0 0 0 %% 8380417=4808194 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_0.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_0 /root_0 /=.
qed.
lemma root_0_0_1 :
  root_0 0 1 %% 8380417=3572223 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_0.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_0 /root_0 /=.
qed.
lemma half_positive_1 : 0<64. proof. done. qed.
lemma width_stride_1 : 64=1*64. proof. done. qed.
lemma parent_1_0 : 0<=0<2. proof. done. qed.
lemma parent_1_1 : 0<=1<2. proof. done. qed.
op root_1 (b side:int) = if side=0 then MLDSALayer.roots (0) b else -(MLDSALayer.roots (0) b).
lemma edge_1 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances1.Layer1.Shared.stage ap out 64 2 (MLDSALayer.roots (0)) => 0<=b<2 => 0<=side<2 => root_1 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 64 (2*64*b) (2*64*b+side*64) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<64 =>
  observe out (2*64*b+j) %% 8380417 =
    (observe ap (2*64*b+j)+(MLDSALayer.roots (0) b)*observe ap (2*64*b+64+j)) %% 8380417 /\
  observe out (2*64*b+64+j) %% 8380417 =
    (observe ap (2*64*b+j)-(MLDSALayer.roots (0) b)*observe ap (2*64*b+64+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*64*b+j)+(MLDSALayer.roots (0) b)*observe ap (2*64*b+64+j) =
      observe ap (2*64*b+j)+observe ap (2*64*b+64+j)*(MLDSALayer.roots (0) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*64*b+j)-(MLDSALayer.roots (0) b)*observe ap (2*64*b+64+j) =
    observe ap (2*64*b+j)-observe ap (2*64*b+64+j)*(MLDSALayer.roots (0) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 64 (2*64*b) (MLDSALayer.roots (0) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 64 (2*64*b) (2*64*b+side*64)
  (root_1 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_1_0_0 :
  root_1 0 0 %% 8380417=3765607 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_1.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_1 /root_1 /=.
qed.
lemma root_1_0_1 :
  root_1 0 1 %% 8380417=4614810 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_1.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_1 /root_1 /=.
qed.
lemma root_1_1_0 :
  root_1 1 0 %% 8380417=3761513 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_1.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_1 /root_1 /=.
qed.
lemma root_1_1_1 :
  root_1 1 1 %% 8380417=4618904 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_1.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_1 /root_1 /=.
qed.
lemma half_positive_2 : 0<32. proof. done. qed.
lemma width_stride_2 : 32=1*32. proof. done. qed.
lemma parent_2_0 : 0<=0<4. proof. done. qed.
lemma parent_2_1 : 0<=1<4. proof. done. qed.
lemma parent_2_2 : 0<=2<4. proof. done. qed.
lemma parent_2_3 : 0<=3<4. proof. done. qed.
op root_2 (b side:int) = if side=0 then MLDSALayer.roots (2) b else -(MLDSALayer.roots (2) b).
lemma edge_2 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances2.Layer2.Shared.stage ap out 32 4 (MLDSALayer.roots (2)) => 0<=b<4 => 0<=side<2 => root_2 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 32 (2*32*b) (2*32*b+side*32) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<32 =>
  observe out (2*32*b+j) %% 8380417 =
    (observe ap (2*32*b+j)+(MLDSALayer.roots (2) b)*observe ap (2*32*b+32+j)) %% 8380417 /\
  observe out (2*32*b+32+j) %% 8380417 =
    (observe ap (2*32*b+j)-(MLDSALayer.roots (2) b)*observe ap (2*32*b+32+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*32*b+j)+(MLDSALayer.roots (2) b)*observe ap (2*32*b+32+j) =
      observe ap (2*32*b+j)+observe ap (2*32*b+32+j)*(MLDSALayer.roots (2) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*32*b+j)-(MLDSALayer.roots (2) b)*observe ap (2*32*b+32+j) =
    observe ap (2*32*b+j)-observe ap (2*32*b+32+j)*(MLDSALayer.roots (2) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 32 (2*32*b) (MLDSALayer.roots (2) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 32 (2*32*b) (2*32*b+side*32)
  (root_2 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_2_0_0 :
  root_2 0 0 %% 8380417=5178923 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_0_1 :
  root_2 0 1 %% 8380417=3201494 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_1_0 :
  root_2 1 0 %% 8380417=5496691 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_1_1 :
  root_2 1 1 %% 8380417=2883726 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_2_0 :
  root_2 2 0 %% 8380417=5234739 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 4) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_2_1 :
  root_2 2 1 %% 8380417=3145678 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 5) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_3_0 :
  root_2 3 0 %% 8380417=5178987 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 6) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma root_2_3_1 :
  root_2 3 1 %% 8380417=3201430 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 7) _ _ SourceComposition_MLDSA.source_child_row_2.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_2 /root_2 /=.
qed.
lemma half_positive_3 : 0<16. proof. done. qed.
lemma width_stride_3 : 16=1*16. proof. done. qed.
lemma parent_3_0 : 0<=0<8. proof. done. qed.
lemma parent_3_1 : 0<=1<8. proof. done. qed.
lemma parent_3_2 : 0<=2<8. proof. done. qed.
lemma parent_3_3 : 0<=3<8. proof. done. qed.
lemma parent_3_4 : 0<=4<8. proof. done. qed.
lemma parent_3_5 : 0<=5<8. proof. done. qed.
lemma parent_3_6 : 0<=6<8. proof. done. qed.
lemma parent_3_7 : 0<=7<8. proof. done. qed.
op root_3 (b side:int) = if side=0 then MLDSALayer.roots (6) b else -(MLDSALayer.roots (6) b).
lemma edge_3 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances3.Layer3.Shared.stage ap out 16 8 (MLDSALayer.roots (6)) => 0<=b<8 => 0<=side<2 => root_3 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 16 (2*16*b) (2*16*b+side*16) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<16 =>
  observe out (2*16*b+j) %% 8380417 =
    (observe ap (2*16*b+j)+(MLDSALayer.roots (6) b)*observe ap (2*16*b+16+j)) %% 8380417 /\
  observe out (2*16*b+16+j) %% 8380417 =
    (observe ap (2*16*b+j)-(MLDSALayer.roots (6) b)*observe ap (2*16*b+16+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*16*b+j)+(MLDSALayer.roots (6) b)*observe ap (2*16*b+16+j) =
      observe ap (2*16*b+j)+observe ap (2*16*b+16+j)*(MLDSALayer.roots (6) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*16*b+j)-(MLDSALayer.roots (6) b)*observe ap (2*16*b+16+j) =
    observe ap (2*16*b+j)-observe ap (2*16*b+16+j)*(MLDSALayer.roots (6) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 16 (2*16*b) (MLDSALayer.roots (6) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 16 (2*16*b) (2*16*b+side*16)
  (root_3 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_3_0_0 :
  root_3 0 0 %% 8380417=7778734 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_0_1 :
  root_3 0 1 %% 8380417=601683 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_1_0 :
  root_3 1 0 %% 8380417=3542485 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_1_1 :
  root_3 1 1 %% 8380417=4837932 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_2_0 :
  root_3 2 0 %% 8380417=2682288 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 4) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_2_1 :
  root_3 2 1 %% 8380417=5698129 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 5) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_3_0 :
  root_3 3 0 %% 8380417=2129892 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 6) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_3_1 :
  root_3 3 1 %% 8380417=6250525 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 7) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_4_0 :
  root_3 4 0 %% 8380417=3764867 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 8) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_4_1 :
  root_3 4 1 %% 8380417=4615550 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 9) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_5_0 :
  root_3 5 0 %% 8380417=7375178 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 10) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_5_1 :
  root_3 5 1 %% 8380417=1005239 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 11) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_6_0 :
  root_3 6 0 %% 8380417=557458 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 12) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_6_1 :
  root_3 6 1 %% 8380417=7822959 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 13) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_7_0 :
  root_3 7 0 %% 8380417=7159240 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 14) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma root_3_7_1 :
  root_3 7 1 %% 8380417=1221177 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 15) _ _ SourceComposition_MLDSA.source_child_row_3.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_3 /root_3 /=.
qed.
lemma half_positive_4 : 0<8. proof. done. qed.
lemma width_stride_4 : 8=1*8. proof. done. qed.
lemma parent_4_0 : 0<=0<16. proof. done. qed.
lemma parent_4_1 : 0<=1<16. proof. done. qed.
lemma parent_4_2 : 0<=2<16. proof. done. qed.
lemma parent_4_3 : 0<=3<16. proof. done. qed.
lemma parent_4_4 : 0<=4<16. proof. done. qed.
lemma parent_4_5 : 0<=5<16. proof. done. qed.
lemma parent_4_6 : 0<=6<16. proof. done. qed.
lemma parent_4_7 : 0<=7<16. proof. done. qed.
lemma parent_4_8 : 0<=8<16. proof. done. qed.
lemma parent_4_9 : 0<=9<16. proof. done. qed.
lemma parent_4_10 : 0<=10<16. proof. done. qed.
lemma parent_4_11 : 0<=11<16. proof. done. qed.
lemma parent_4_12 : 0<=12<16. proof. done. qed.
lemma parent_4_13 : 0<=13<16. proof. done. qed.
lemma parent_4_14 : 0<=14<16. proof. done. qed.
lemma parent_4_15 : 0<=15<16. proof. done. qed.
op root_4 (b side:int) = if side=0 then MLDSALayer.roots (14) b else -(MLDSALayer.roots (14) b).
lemma edge_4 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances4.Layer4.Shared.stage ap out 8 16 (MLDSALayer.roots (14)) => 0<=b<16 => 0<=side<2 => root_4 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 8 (2*8*b) (2*8*b+side*8) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<8 =>
  observe out (2*8*b+j) %% 8380417 =
    (observe ap (2*8*b+j)+(MLDSALayer.roots (14) b)*observe ap (2*8*b+8+j)) %% 8380417 /\
  observe out (2*8*b+8+j) %% 8380417 =
    (observe ap (2*8*b+j)-(MLDSALayer.roots (14) b)*observe ap (2*8*b+8+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*8*b+j)+(MLDSALayer.roots (14) b)*observe ap (2*8*b+8+j) =
      observe ap (2*8*b+j)+observe ap (2*8*b+8+j)*(MLDSALayer.roots (14) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*8*b+j)-(MLDSALayer.roots (14) b)*observe ap (2*8*b+8+j) =
    observe ap (2*8*b+j)-observe ap (2*8*b+8+j)*(MLDSALayer.roots (14) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 8 (2*8*b) (MLDSALayer.roots (14) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 8 (2*8*b) (2*8*b+side*8)
  (root_4 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_4_0_0 :
  root_4 0 0 %% 8380417=5010068 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_0_1 :
  root_4 0 1 %% 8380417=3370349 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_1_0 :
  root_4 1 0 %% 8380417=4317364 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_1_1 :
  root_4 1 1 %% 8380417=4063053 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_2_0 :
  root_4 2 0 %% 8380417=2663378 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 4) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_2_1 :
  root_4 2 1 %% 8380417=5717039 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 5) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_3_0 :
  root_4 3 0 %% 8380417=6705802 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 6) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_3_1 :
  root_4 3 1 %% 8380417=1674615 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 7) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_4_0 :
  root_4 4 0 %% 8380417=4855975 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 8) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_4_1 :
  root_4 4 1 %% 8380417=3524442 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 9) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_5_0 :
  root_4 5 0 %% 8380417=7946292 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 10) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_5_1 :
  root_4 5 1 %% 8380417=434125 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 11) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_6_0 :
  root_4 6 0 %% 8380417=676590 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 12) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_6_1 :
  root_4 6 1 %% 8380417=7703827 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 13) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_7_0 :
  root_4 7 0 %% 8380417=7044481 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 14) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_7_1 :
  root_4 7 1 %% 8380417=1335936 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 15) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_8_0 :
  root_4 8 0 %% 8380417=5152541 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 16) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_8_1 :
  root_4 8 1 %% 8380417=3227876 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 17) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_9_0 :
  root_4 9 0 %% 8380417=1714295 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 18) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_9_1 :
  root_4 9 1 %% 8380417=6666122 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 19) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_10_0 :
  root_4 10 0 %% 8380417=2453983 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 20) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_10_1 :
  root_4 10 1 %% 8380417=5926434 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 21) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_11_0 :
  root_4 11 0 %% 8380417=1460718 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 22) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_11_1 :
  root_4 11 1 %% 8380417=6919699 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 23) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_12_0 :
  root_4 12 0 %% 8380417=7737789 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 24) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_12_1 :
  root_4 12 1 %% 8380417=642628 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 25) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_13_0 :
  root_4 13 0 %% 8380417=4795319 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 26) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_13_1 :
  root_4 13 1 %% 8380417=3585098 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 27) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_14_0 :
  root_4 14 0 %% 8380417=2815639 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 28) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_14_1 :
  root_4 14 1 %% 8380417=5564778 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 29) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_15_0 :
  root_4 15 0 %% 8380417=2283733 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 30) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma root_4_15_1 :
  root_4 15 1 %% 8380417=6096684 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 31) _ _ SourceComposition_MLDSA.source_child_row_4.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_4 /root_4 /=.
qed.
lemma half_positive_5 : 0<4. proof. done. qed.
lemma width_stride_5 : 4=1*4. proof. done. qed.
lemma parent_5_0 : 0<=0<32. proof. done. qed.
lemma parent_5_1 : 0<=1<32. proof. done. qed.
lemma parent_5_2 : 0<=2<32. proof. done. qed.
lemma parent_5_3 : 0<=3<32. proof. done. qed.
lemma parent_5_4 : 0<=4<32. proof. done. qed.
lemma parent_5_5 : 0<=5<32. proof. done. qed.
lemma parent_5_6 : 0<=6<32. proof. done. qed.
lemma parent_5_7 : 0<=7<32. proof. done. qed.
lemma parent_5_8 : 0<=8<32. proof. done. qed.
lemma parent_5_9 : 0<=9<32. proof. done. qed.
lemma parent_5_10 : 0<=10<32. proof. done. qed.
lemma parent_5_11 : 0<=11<32. proof. done. qed.
lemma parent_5_12 : 0<=12<32. proof. done. qed.
lemma parent_5_13 : 0<=13<32. proof. done. qed.
lemma parent_5_14 : 0<=14<32. proof. done. qed.
lemma parent_5_15 : 0<=15<32. proof. done. qed.
lemma parent_5_16 : 0<=16<32. proof. done. qed.
lemma parent_5_17 : 0<=17<32. proof. done. qed.
lemma parent_5_18 : 0<=18<32. proof. done. qed.
lemma parent_5_19 : 0<=19<32. proof. done. qed.
lemma parent_5_20 : 0<=20<32. proof. done. qed.
lemma parent_5_21 : 0<=21<32. proof. done. qed.
lemma parent_5_22 : 0<=22<32. proof. done. qed.
lemma parent_5_23 : 0<=23<32. proof. done. qed.
lemma parent_5_24 : 0<=24<32. proof. done. qed.
lemma parent_5_25 : 0<=25<32. proof. done. qed.
lemma parent_5_26 : 0<=26<32. proof. done. qed.
lemma parent_5_27 : 0<=27<32. proof. done. qed.
lemma parent_5_28 : 0<=28<32. proof. done. qed.
lemma parent_5_29 : 0<=29<32. proof. done. qed.
lemma parent_5_30 : 0<=30<32. proof. done. qed.
lemma parent_5_31 : 0<=31<32. proof. done. qed.
op root_5 (b side:int) = if side=0 then MLDSALayer.roots (30) b else -(MLDSALayer.roots (30) b).
lemma edge_5 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances5.Layer5.Shared.stage ap out 4 32 (MLDSALayer.roots (30)) => 0<=b<32 => 0<=side<2 => root_5 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 4 (2*4*b) (2*4*b+side*4) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<4 =>
  observe out (2*4*b+j) %% 8380417 =
    (observe ap (2*4*b+j)+(MLDSALayer.roots (30) b)*observe ap (2*4*b+4+j)) %% 8380417 /\
  observe out (2*4*b+4+j) %% 8380417 =
    (observe ap (2*4*b+j)-(MLDSALayer.roots (30) b)*observe ap (2*4*b+4+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*4*b+j)+(MLDSALayer.roots (30) b)*observe ap (2*4*b+4+j) =
      observe ap (2*4*b+j)+observe ap (2*4*b+4+j)*(MLDSALayer.roots (30) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*4*b+j)-(MLDSALayer.roots (30) b)*observe ap (2*4*b+4+j) =
    observe ap (2*4*b+j)-observe ap (2*4*b+4+j)*(MLDSALayer.roots (30) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 4 (2*4*b) (MLDSALayer.roots (30) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 4 (2*4*b) (2*4*b+side*4)
  (root_5 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_5_0_0 :
  root_5 0 0 %% 8380417=3602218 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_0_1 :
  root_5 0 1 %% 8380417=4778199 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_1_0 :
  root_5 1 0 %% 8380417=3182878 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_1_1 :
  root_5 1 1 %% 8380417=5197539 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_2_0 :
  root_5 2 0 %% 8380417=2740543 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 4) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_2_1 :
  root_5 2 1 %% 8380417=5639874 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 5) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_3_0 :
  root_5 3 0 %% 8380417=4793971 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 6) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_3_1 :
  root_5 3 1 %% 8380417=3586446 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 7) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_4_0 :
  root_5 4 0 %% 8380417=5269599 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 8) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_4_1 :
  root_5 4 1 %% 8380417=3110818 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 9) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_5_0 :
  root_5 5 0 %% 8380417=2101410 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 10) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_5_1 :
  root_5 5 1 %% 8380417=6279007 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 11) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_6_0 :
  root_5 6 0 %% 8380417=3704823 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 12) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_6_1 :
  root_5 6 1 %% 8380417=4675594 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 13) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_7_0 :
  root_5 7 0 %% 8380417=1159875 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 14) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_7_1 :
  root_5 7 1 %% 8380417=7220542 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 15) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_8_0 :
  root_5 8 0 %% 8380417=394148 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 16) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_8_1 :
  root_5 8 1 %% 8380417=7986269 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 17) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_9_0 :
  root_5 9 0 %% 8380417=928749 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 18) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_9_1 :
  root_5 9 1 %% 8380417=7451668 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 19) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_10_0 :
  root_5 10 0 %% 8380417=1095468 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 20) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_10_1 :
  root_5 10 1 %% 8380417=7284949 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 21) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_11_0 :
  root_5 11 0 %% 8380417=4874037 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 22) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_11_1 :
  root_5 11 1 %% 8380417=3506380 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 23) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_12_0 :
  root_5 12 0 %% 8380417=2071829 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 24) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_12_1 :
  root_5 12 1 %% 8380417=6308588 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 25) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_13_0 :
  root_5 13 0 %% 8380417=4361428 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 26) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_13_1 :
  root_5 13 1 %% 8380417=4018989 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 27) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_14_0 :
  root_5 14 0 %% 8380417=3241972 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 28) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_14_1 :
  root_5 14 1 %% 8380417=5138445 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 29) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_15_0 :
  root_5 15 0 %% 8380417=2156050 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 30) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_15_1 :
  root_5 15 1 %% 8380417=6224367 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 31) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_16_0 :
  root_5 16 0 %% 8380417=3415069 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 32) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_16_1 :
  root_5 16 1 %% 8380417=4965348 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 33) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_17_0 :
  root_5 17 0 %% 8380417=1759347 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 34) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_17_1 :
  root_5 17 1 %% 8380417=6621070 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 35) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_18_0 :
  root_5 18 0 %% 8380417=7562881 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 36) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_18_1 :
  root_5 18 1 %% 8380417=817536 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 37) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_19_0 :
  root_5 19 0 %% 8380417=4805951 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 38) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_19_1 :
  root_5 19 1 %% 8380417=3574466 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 39) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_20_0 :
  root_5 20 0 %% 8380417=3756790 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 40) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_20_1 :
  root_5 20 1 %% 8380417=4623627 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 41) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_21_0 :
  root_5 21 0 %% 8380417=6444618 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 42) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_21_1 :
  root_5 21 1 %% 8380417=1935799 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 43) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_22_0 :
  root_5 22 0 %% 8380417=6663429 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 44) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_22_1 :
  root_5 22 1 %% 8380417=1716988 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 45) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_23_0 :
  root_5 23 0 %% 8380417=4430364 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 46) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_23_1 :
  root_5 23 1 %% 8380417=3950053 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 47) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_24_0 :
  root_5 24 0 %% 8380417=5483103 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 48) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_24_1 :
  root_5 24 1 %% 8380417=2897314 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 49) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_25_0 :
  root_5 25 0 %% 8380417=3192354 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 50) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_25_1 :
  root_5 25 1 %% 8380417=5188063 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 51) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_26_0 :
  root_5 26 0 %% 8380417=556856 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 52) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_26_1 :
  root_5 26 1 %% 8380417=7823561 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 53) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_27_0 :
  root_5 27 0 %% 8380417=3870317 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 54) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_27_1 :
  root_5 27 1 %% 8380417=4510100 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 55) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_28_0 :
  root_5 28 0 %% 8380417=2917338 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 56) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_28_1 :
  root_5 28 1 %% 8380417=5463079 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 57) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_29_0 :
  root_5 29 0 %% 8380417=1853806 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 58) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_29_1 :
  root_5 29 1 %% 8380417=6526611 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 59) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_30_0 :
  root_5 30 0 %% 8380417=3345963 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 60) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_30_1 :
  root_5 30 1 %% 8380417=5034454 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 61) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_31_0 :
  root_5 31 0 %% 8380417=1858416 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 62) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma root_5_31_1 :
  root_5 31 1 %% 8380417=6522001 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 63) _ _ SourceComposition_MLDSA.source_child_row_5.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_5 /root_5 /=.
qed.
lemma half_positive_6 : 0<2. proof. done. qed.
lemma width_stride_6 : 2=1*2. proof. done. qed.
lemma parent_6_0 : 0<=0<64. proof. done. qed.
lemma parent_6_1 : 0<=1<64. proof. done. qed.
lemma parent_6_2 : 0<=2<64. proof. done. qed.
lemma parent_6_3 : 0<=3<64. proof. done. qed.
lemma parent_6_4 : 0<=4<64. proof. done. qed.
lemma parent_6_5 : 0<=5<64. proof. done. qed.
lemma parent_6_6 : 0<=6<64. proof. done. qed.
lemma parent_6_7 : 0<=7<64. proof. done. qed.
lemma parent_6_8 : 0<=8<64. proof. done. qed.
lemma parent_6_9 : 0<=9<64. proof. done. qed.
lemma parent_6_10 : 0<=10<64. proof. done. qed.
lemma parent_6_11 : 0<=11<64. proof. done. qed.
lemma parent_6_12 : 0<=12<64. proof. done. qed.
lemma parent_6_13 : 0<=13<64. proof. done. qed.
lemma parent_6_14 : 0<=14<64. proof. done. qed.
lemma parent_6_15 : 0<=15<64. proof. done. qed.
lemma parent_6_16 : 0<=16<64. proof. done. qed.
lemma parent_6_17 : 0<=17<64. proof. done. qed.
lemma parent_6_18 : 0<=18<64. proof. done. qed.
lemma parent_6_19 : 0<=19<64. proof. done. qed.
lemma parent_6_20 : 0<=20<64. proof. done. qed.
lemma parent_6_21 : 0<=21<64. proof. done. qed.
lemma parent_6_22 : 0<=22<64. proof. done. qed.
lemma parent_6_23 : 0<=23<64. proof. done. qed.
lemma parent_6_24 : 0<=24<64. proof. done. qed.
lemma parent_6_25 : 0<=25<64. proof. done. qed.
lemma parent_6_26 : 0<=26<64. proof. done. qed.
lemma parent_6_27 : 0<=27<64. proof. done. qed.
lemma parent_6_28 : 0<=28<64. proof. done. qed.
lemma parent_6_29 : 0<=29<64. proof. done. qed.
lemma parent_6_30 : 0<=30<64. proof. done. qed.
lemma parent_6_31 : 0<=31<64. proof. done. qed.
lemma parent_6_32 : 0<=32<64. proof. done. qed.
lemma parent_6_33 : 0<=33<64. proof. done. qed.
lemma parent_6_34 : 0<=34<64. proof. done. qed.
lemma parent_6_35 : 0<=35<64. proof. done. qed.
lemma parent_6_36 : 0<=36<64. proof. done. qed.
lemma parent_6_37 : 0<=37<64. proof. done. qed.
lemma parent_6_38 : 0<=38<64. proof. done. qed.
lemma parent_6_39 : 0<=39<64. proof. done. qed.
lemma parent_6_40 : 0<=40<64. proof. done. qed.
lemma parent_6_41 : 0<=41<64. proof. done. qed.
lemma parent_6_42 : 0<=42<64. proof. done. qed.
lemma parent_6_43 : 0<=43<64. proof. done. qed.
lemma parent_6_44 : 0<=44<64. proof. done. qed.
lemma parent_6_45 : 0<=45<64. proof. done. qed.
lemma parent_6_46 : 0<=46<64. proof. done. qed.
lemma parent_6_47 : 0<=47<64. proof. done. qed.
lemma parent_6_48 : 0<=48<64. proof. done. qed.
lemma parent_6_49 : 0<=49<64. proof. done. qed.
lemma parent_6_50 : 0<=50<64. proof. done. qed.
lemma parent_6_51 : 0<=51<64. proof. done. qed.
lemma parent_6_52 : 0<=52<64. proof. done. qed.
lemma parent_6_53 : 0<=53<64. proof. done. qed.
lemma parent_6_54 : 0<=54<64. proof. done. qed.
lemma parent_6_55 : 0<=55<64. proof. done. qed.
lemma parent_6_56 : 0<=56<64. proof. done. qed.
lemma parent_6_57 : 0<=57<64. proof. done. qed.
lemma parent_6_58 : 0<=58<64. proof. done. qed.
lemma parent_6_59 : 0<=59<64. proof. done. qed.
lemma parent_6_60 : 0<=60<64. proof. done. qed.
lemma parent_6_61 : 0<=61<64. proof. done. qed.
lemma parent_6_62 : 0<=62<64. proof. done. qed.
lemma parent_6_63 : 0<=63<64. proof. done. qed.
op root_6 (b side:int) = if side=0 then MLDSALayer.roots (62) b else -(MLDSALayer.roots (62) b).
lemma edge_6 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances6.Layer6.Shared.stage ap out 2 64 (MLDSALayer.roots (62)) => 0<=b<64 => 0<=side<2 => root_6 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 2 (2*2*b) (2*2*b+side*2) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<2 =>
  observe out (2*2*b+j) %% 8380417 =
    (observe ap (2*2*b+j)+(MLDSALayer.roots (62) b)*observe ap (2*2*b+2+j)) %% 8380417 /\
  observe out (2*2*b+2+j) %% 8380417 =
    (observe ap (2*2*b+j)-(MLDSALayer.roots (62) b)*observe ap (2*2*b+2+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*2*b+j)+(MLDSALayer.roots (62) b)*observe ap (2*2*b+2+j) =
      observe ap (2*2*b+j)+observe ap (2*2*b+2+j)*(MLDSALayer.roots (62) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*2*b+j)-(MLDSALayer.roots (62) b)*observe ap (2*2*b+2+j) =
    observe ap (2*2*b+j)-observe ap (2*2*b+2+j)*(MLDSALayer.roots (62) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 2 (2*2*b) (MLDSALayer.roots (62) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 2 (2*2*b) (2*2*b+side*2)
  (root_6 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_6_0_0 :
  root_6 0 0 %% 8380417=3073009 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_0_1 :
  root_6 0 1 %% 8380417=5307408 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_1_0 :
  root_6 1 0 %% 8380417=1277625 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_1_1 :
  root_6 1 1 %% 8380417=7102792 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_2_0 :
  root_6 2 0 %% 8380417=5744944 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 4) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_2_1 :
  root_6 2 1 %% 8380417=2635473 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 5) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_3_0 :
  root_6 3 0 %% 8380417=3852015 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 6) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_3_1 :
  root_6 3 1 %% 8380417=4528402 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 7) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_4_0 :
  root_6 4 0 %% 8380417=4183372 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 8) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_4_1 :
  root_6 4 1 %% 8380417=4197045 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 9) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_5_0 :
  root_6 5 0 %% 8380417=5157610 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 10) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_5_1 :
  root_6 5 1 %% 8380417=3222807 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 11) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_6_0 :
  root_6 6 0 %% 8380417=5258977 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 12) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_6_1 :
  root_6 6 1 %% 8380417=3121440 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 13) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_7_0 :
  root_6 7 0 %% 8380417=8106357 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 14) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_7_1 :
  root_6 7 1 %% 8380417=274060 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 15) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_8_0 :
  root_6 8 0 %% 8380417=2508980 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 16) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_8_1 :
  root_6 8 1 %% 8380417=5871437 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 17) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_9_0 :
  root_6 9 0 %% 8380417=2028118 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 18) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_9_1 :
  root_6 9 1 %% 8380417=6352299 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 19) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_10_0 :
  root_6 10 0 %% 8380417=1937570 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 20) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_10_1 :
  root_6 10 1 %% 8380417=6442847 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 21) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_11_0 :
  root_6 11 0 %% 8380417=4564692 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 22) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_11_1 :
  root_6 11 1 %% 8380417=3815725 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 23) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_12_0 :
  root_6 12 0 %% 8380417=2811291 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 24) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_12_1 :
  root_6 12 1 %% 8380417=5569126 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 25) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_13_0 :
  root_6 13 0 %% 8380417=5396636 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 26) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_13_1 :
  root_6 13 1 %% 8380417=2983781 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 27) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_14_0 :
  root_6 14 0 %% 8380417=7270901 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 28) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_14_1 :
  root_6 14 1 %% 8380417=1109516 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 29) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_15_0 :
  root_6 15 0 %% 8380417=4158088 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 30) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_15_1 :
  root_6 15 1 %% 8380417=4222329 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 31) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_16_0 :
  root_6 16 0 %% 8380417=1528066 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 32) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_16_1 :
  root_6 16 1 %% 8380417=6852351 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 33) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_17_0 :
  root_6 17 0 %% 8380417=482649 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 34) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_17_1 :
  root_6 17 1 %% 8380417=7897768 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 35) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_18_0 :
  root_6 18 0 %% 8380417=1148858 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 36) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_18_1 :
  root_6 18 1 %% 8380417=7231559 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 37) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_19_0 :
  root_6 19 0 %% 8380417=5418153 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 38) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_19_1 :
  root_6 19 1 %% 8380417=2962264 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 39) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_20_0 :
  root_6 20 0 %% 8380417=7814814 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 40) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_20_1 :
  root_6 20 1 %% 8380417=565603 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 41) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_21_0 :
  root_6 21 0 %% 8380417=169688 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 42) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_21_1 :
  root_6 21 1 %% 8380417=8210729 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 43) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_22_0 :
  root_6 22 0 %% 8380417=2462444 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 44) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_22_1 :
  root_6 22 1 %% 8380417=5917973 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 45) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_23_0 :
  root_6 23 0 %% 8380417=5046034 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 46) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_23_1 :
  root_6 23 1 %% 8380417=3334383 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 47) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_24_0 :
  root_6 24 0 %% 8380417=4213992 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 48) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_24_1 :
  root_6 24 1 %% 8380417=4166425 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 49) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_25_0 :
  root_6 25 0 %% 8380417=4892034 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 50) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_25_1 :
  root_6 25 1 %% 8380417=3488383 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 51) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_26_0 :
  root_6 26 0 %% 8380417=1987814 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 52) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_26_1 :
  root_6 26 1 %% 8380417=6392603 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 53) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_27_0 :
  root_6 27 0 %% 8380417=5183169 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 54) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_27_1 :
  root_6 27 1 %% 8380417=3197248 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 55) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_28_0 :
  root_6 28 0 %% 8380417=1736313 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 56) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_28_1 :
  root_6 28 1 %% 8380417=6644104 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 57) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_29_0 :
  root_6 29 0 %% 8380417=235407 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 58) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_29_1 :
  root_6 29 1 %% 8380417=8145010 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 59) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_30_0 :
  root_6 30 0 %% 8380417=5130263 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 60) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_30_1 :
  root_6 30 1 %% 8380417=3250154 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 61) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_31_0 :
  root_6 31 0 %% 8380417=3258457 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 62) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_31_1 :
  root_6 31 1 %% 8380417=5121960 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 63) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_32_0 :
  root_6 32 0 %% 8380417=5801164 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 64) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_32_1 :
  root_6 32 1 %% 8380417=2579253 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 65) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_33_0 :
  root_6 33 0 %% 8380417=1787943 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 66) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_33_1 :
  root_6 33 1 %% 8380417=6592474 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 67) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_34_0 :
  root_6 34 0 %% 8380417=5989328 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 68) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_34_1 :
  root_6 34 1 %% 8380417=2391089 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 69) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_35_0 :
  root_6 35 0 %% 8380417=6125690 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 70) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_35_1 :
  root_6 35 1 %% 8380417=2254727 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 71) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_36_0 :
  root_6 36 0 %% 8380417=3482206 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 72) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_36_1 :
  root_6 36 1 %% 8380417=4898211 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 73) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_37_0 :
  root_6 37 0 %% 8380417=4197502 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 74) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_37_1 :
  root_6 37 1 %% 8380417=4182915 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 75) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_38_0 :
  root_6 38 0 %% 8380417=7080401 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 76) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_38_1 :
  root_6 38 1 %% 8380417=1300016 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 77) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_39_0 :
  root_6 39 0 %% 8380417=6018354 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 78) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_39_1 :
  root_6 39 1 %% 8380417=2362063 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 79) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_40_0 :
  root_6 40 0 %% 8380417=7062739 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 80) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_40_1 :
  root_6 40 1 %% 8380417=1317678 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 81) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_41_0 :
  root_6 41 0 %% 8380417=2461387 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 82) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_41_1 :
  root_6 41 1 %% 8380417=5919030 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 83) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_42_0 :
  root_6 42 0 %% 8380417=3035980 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 84) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_42_1 :
  root_6 42 1 %% 8380417=5344437 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 85) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_43_0 :
  root_6 43 0 %% 8380417=621164 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 86) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_43_1 :
  root_6 43 1 %% 8380417=7759253 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 87) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_44_0 :
  root_6 44 0 %% 8380417=3901472 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 88) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_44_1 :
  root_6 44 1 %% 8380417=4478945 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 89) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_45_0 :
  root_6 45 0 %% 8380417=7153756 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 90) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_45_1 :
  root_6 45 1 %% 8380417=1226661 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 91) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_46_0 :
  root_6 46 0 %% 8380417=2925816 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 92) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_46_1 :
  root_6 46 1 %% 8380417=5454601 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 93) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_47_0 :
  root_6 47 0 %% 8380417=3374250 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 94) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_47_1 :
  root_6 47 1 %% 8380417=5006167 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 95) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_48_0 :
  root_6 48 0 %% 8380417=1356448 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 96) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_48_1 :
  root_6 48 1 %% 8380417=7023969 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 97) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_49_0 :
  root_6 49 0 %% 8380417=5604662 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 98) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_49_1 :
  root_6 49 1 %% 8380417=2775755 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 99) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_50_0 :
  root_6 50 0 %% 8380417=2683270 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 100) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_50_1 :
  root_6 50 1 %% 8380417=5697147 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 101) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_51_0 :
  root_6 51 0 %% 8380417=5601629 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 102) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_51_1 :
  root_6 51 1 %% 8380417=2778788 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 103) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_52_0 :
  root_6 52 0 %% 8380417=4912752 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 104) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_52_1 :
  root_6 52 1 %% 8380417=3467665 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 105) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_53_0 :
  root_6 53 0 %% 8380417=2312838 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 106) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_53_1 :
  root_6 53 1 %% 8380417=6067579 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 107) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_54_0 :
  root_6 54 0 %% 8380417=7727142 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 108) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_54_1 :
  root_6 54 1 %% 8380417=653275 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 109) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_55_0 :
  root_6 55 0 %% 8380417=7921254 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 110) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_55_1 :
  root_6 55 1 %% 8380417=459163 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 111) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_56_0 :
  root_6 56 0 %% 8380417=348812 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 112) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_56_1 :
  root_6 56 1 %% 8380417=8031605 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 113) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_57_0 :
  root_6 57 0 %% 8380417=8052569 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 114) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_57_1 :
  root_6 57 1 %% 8380417=327848 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 115) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_58_0 :
  root_6 58 0 %% 8380417=1011223 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 116) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_58_1 :
  root_6 58 1 %% 8380417=7369194 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 117) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_59_0 :
  root_6 59 0 %% 8380417=6026202 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 118) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_59_1 :
  root_6 59 1 %% 8380417=2354215 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 119) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_60_0 :
  root_6 60 0 %% 8380417=4561790 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 120) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_60_1 :
  root_6 60 1 %% 8380417=3818627 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 121) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_61_0 :
  root_6 61 0 %% 8380417=6458164 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 122) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_61_1 :
  root_6 61 1 %% 8380417=1922253 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 123) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_62_0 :
  root_6 62 0 %% 8380417=6143691 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 124) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_62_1 :
  root_6 62 1 %% 8380417=2236726 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 125) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_63_0 :
  root_6 63 0 %% 8380417=1744507 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 126) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma root_6_63_1 :
  root_6 63 1 %% 8380417=6635910 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 127) _ _ SourceComposition_MLDSA.source_child_row_6.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_6 /root_6 /=.
qed.
lemma half_positive_7 : 0<1. proof. done. qed.
lemma width_stride_7 : 1=1*1. proof. done. qed.
lemma parent_7_0 : 0<=0<128. proof. done. qed.
lemma parent_7_1 : 0<=1<128. proof. done. qed.
lemma parent_7_2 : 0<=2<128. proof. done. qed.
lemma parent_7_3 : 0<=3<128. proof. done. qed.
lemma parent_7_4 : 0<=4<128. proof. done. qed.
lemma parent_7_5 : 0<=5<128. proof. done. qed.
lemma parent_7_6 : 0<=6<128. proof. done. qed.
lemma parent_7_7 : 0<=7<128. proof. done. qed.
lemma parent_7_8 : 0<=8<128. proof. done. qed.
lemma parent_7_9 : 0<=9<128. proof. done. qed.
lemma parent_7_10 : 0<=10<128. proof. done. qed.
lemma parent_7_11 : 0<=11<128. proof. done. qed.
lemma parent_7_12 : 0<=12<128. proof. done. qed.
lemma parent_7_13 : 0<=13<128. proof. done. qed.
lemma parent_7_14 : 0<=14<128. proof. done. qed.
lemma parent_7_15 : 0<=15<128. proof. done. qed.
lemma parent_7_16 : 0<=16<128. proof. done. qed.
lemma parent_7_17 : 0<=17<128. proof. done. qed.
lemma parent_7_18 : 0<=18<128. proof. done. qed.
lemma parent_7_19 : 0<=19<128. proof. done. qed.
lemma parent_7_20 : 0<=20<128. proof. done. qed.
lemma parent_7_21 : 0<=21<128. proof. done. qed.
lemma parent_7_22 : 0<=22<128. proof. done. qed.
lemma parent_7_23 : 0<=23<128. proof. done. qed.
lemma parent_7_24 : 0<=24<128. proof. done. qed.
lemma parent_7_25 : 0<=25<128. proof. done. qed.
lemma parent_7_26 : 0<=26<128. proof. done. qed.
lemma parent_7_27 : 0<=27<128. proof. done. qed.
lemma parent_7_28 : 0<=28<128. proof. done. qed.
lemma parent_7_29 : 0<=29<128. proof. done. qed.
lemma parent_7_30 : 0<=30<128. proof. done. qed.
lemma parent_7_31 : 0<=31<128. proof. done. qed.
lemma parent_7_32 : 0<=32<128. proof. done. qed.
lemma parent_7_33 : 0<=33<128. proof. done. qed.
lemma parent_7_34 : 0<=34<128. proof. done. qed.
lemma parent_7_35 : 0<=35<128. proof. done. qed.
lemma parent_7_36 : 0<=36<128. proof. done. qed.
lemma parent_7_37 : 0<=37<128. proof. done. qed.
lemma parent_7_38 : 0<=38<128. proof. done. qed.
lemma parent_7_39 : 0<=39<128. proof. done. qed.
lemma parent_7_40 : 0<=40<128. proof. done. qed.
lemma parent_7_41 : 0<=41<128. proof. done. qed.
lemma parent_7_42 : 0<=42<128. proof. done. qed.
lemma parent_7_43 : 0<=43<128. proof. done. qed.
lemma parent_7_44 : 0<=44<128. proof. done. qed.
lemma parent_7_45 : 0<=45<128. proof. done. qed.
lemma parent_7_46 : 0<=46<128. proof. done. qed.
lemma parent_7_47 : 0<=47<128. proof. done. qed.
lemma parent_7_48 : 0<=48<128. proof. done. qed.
lemma parent_7_49 : 0<=49<128. proof. done. qed.
lemma parent_7_50 : 0<=50<128. proof. done. qed.
lemma parent_7_51 : 0<=51<128. proof. done. qed.
lemma parent_7_52 : 0<=52<128. proof. done. qed.
lemma parent_7_53 : 0<=53<128. proof. done. qed.
lemma parent_7_54 : 0<=54<128. proof. done. qed.
lemma parent_7_55 : 0<=55<128. proof. done. qed.
lemma parent_7_56 : 0<=56<128. proof. done. qed.
lemma parent_7_57 : 0<=57<128. proof. done. qed.
lemma parent_7_58 : 0<=58<128. proof. done. qed.
lemma parent_7_59 : 0<=59<128. proof. done. qed.
lemma parent_7_60 : 0<=60<128. proof. done. qed.
lemma parent_7_61 : 0<=61<128. proof. done. qed.
lemma parent_7_62 : 0<=62<128. proof. done. qed.
lemma parent_7_63 : 0<=63<128. proof. done. qed.
lemma parent_7_64 : 0<=64<128. proof. done. qed.
lemma parent_7_65 : 0<=65<128. proof. done. qed.
lemma parent_7_66 : 0<=66<128. proof. done. qed.
lemma parent_7_67 : 0<=67<128. proof. done. qed.
lemma parent_7_68 : 0<=68<128. proof. done. qed.
lemma parent_7_69 : 0<=69<128. proof. done. qed.
lemma parent_7_70 : 0<=70<128. proof. done. qed.
lemma parent_7_71 : 0<=71<128. proof. done. qed.
lemma parent_7_72 : 0<=72<128. proof. done. qed.
lemma parent_7_73 : 0<=73<128. proof. done. qed.
lemma parent_7_74 : 0<=74<128. proof. done. qed.
lemma parent_7_75 : 0<=75<128. proof. done. qed.
lemma parent_7_76 : 0<=76<128. proof. done. qed.
lemma parent_7_77 : 0<=77<128. proof. done. qed.
lemma parent_7_78 : 0<=78<128. proof. done. qed.
lemma parent_7_79 : 0<=79<128. proof. done. qed.
lemma parent_7_80 : 0<=80<128. proof. done. qed.
lemma parent_7_81 : 0<=81<128. proof. done. qed.
lemma parent_7_82 : 0<=82<128. proof. done. qed.
lemma parent_7_83 : 0<=83<128. proof. done. qed.
lemma parent_7_84 : 0<=84<128. proof. done. qed.
lemma parent_7_85 : 0<=85<128. proof. done. qed.
lemma parent_7_86 : 0<=86<128. proof. done. qed.
lemma parent_7_87 : 0<=87<128. proof. done. qed.
lemma parent_7_88 : 0<=88<128. proof. done. qed.
lemma parent_7_89 : 0<=89<128. proof. done. qed.
lemma parent_7_90 : 0<=90<128. proof. done. qed.
lemma parent_7_91 : 0<=91<128. proof. done. qed.
lemma parent_7_92 : 0<=92<128. proof. done. qed.
lemma parent_7_93 : 0<=93<128. proof. done. qed.
lemma parent_7_94 : 0<=94<128. proof. done. qed.
lemma parent_7_95 : 0<=95<128. proof. done. qed.
lemma parent_7_96 : 0<=96<128. proof. done. qed.
lemma parent_7_97 : 0<=97<128. proof. done. qed.
lemma parent_7_98 : 0<=98<128. proof. done. qed.
lemma parent_7_99 : 0<=99<128. proof. done. qed.
lemma parent_7_100 : 0<=100<128. proof. done. qed.
lemma parent_7_101 : 0<=101<128. proof. done. qed.
lemma parent_7_102 : 0<=102<128. proof. done. qed.
lemma parent_7_103 : 0<=103<128. proof. done. qed.
lemma parent_7_104 : 0<=104<128. proof. done. qed.
lemma parent_7_105 : 0<=105<128. proof. done. qed.
lemma parent_7_106 : 0<=106<128. proof. done. qed.
lemma parent_7_107 : 0<=107<128. proof. done. qed.
lemma parent_7_108 : 0<=108<128. proof. done. qed.
lemma parent_7_109 : 0<=109<128. proof. done. qed.
lemma parent_7_110 : 0<=110<128. proof. done. qed.
lemma parent_7_111 : 0<=111<128. proof. done. qed.
lemma parent_7_112 : 0<=112<128. proof. done. qed.
lemma parent_7_113 : 0<=113<128. proof. done. qed.
lemma parent_7_114 : 0<=114<128. proof. done. qed.
lemma parent_7_115 : 0<=115<128. proof. done. qed.
lemma parent_7_116 : 0<=116<128. proof. done. qed.
lemma parent_7_117 : 0<=117<128. proof. done. qed.
lemma parent_7_118 : 0<=118<128. proof. done. qed.
lemma parent_7_119 : 0<=119<128. proof. done. qed.
lemma parent_7_120 : 0<=120<128. proof. done. qed.
lemma parent_7_121 : 0<=121<128. proof. done. qed.
lemma parent_7_122 : 0<=122<128. proof. done. qed.
lemma parent_7_123 : 0<=123<128. proof. done. qed.
lemma parent_7_124 : 0<=124<128. proof. done. qed.
lemma parent_7_125 : 0<=125<128. proof. done. qed.
lemma parent_7_126 : 0<=126<128. proof. done. qed.
lemma parent_7_127 : 0<=127<128. proof. done. qed.
op root_7 (b side:int) = if side=0 then MLDSALayer.roots (126) b else -(MLDSALayer.roots (126) b).
lemma edge_7 (ap out:BArray1024.t) (b side z:int) :
  MLDSAFullInstances7.Layer7.Shared.stage ap out 1 128 (MLDSALayer.roots (126)) => 0<=b<128 => 0<=side<2 => root_7 b side %% 8380417=z %% 8380417 =>
  edge_contract 8380417 2 1 (2*1*b) (2*1*b+side*1) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<1 =>
  observe out (2*1*b+j) %% 8380417 =
    (observe ap (2*1*b+j)+(MLDSALayer.roots (126) b)*observe ap (2*1*b+1+j)) %% 8380417 /\
  observe out (2*1*b+1+j) %% 8380417 =
    (observe ap (2*1*b+j)-(MLDSALayer.roots (126) b)*observe ap (2*1*b+1+j)) %% 8380417.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*1*b+j)+(MLDSALayer.roots (126) b)*observe ap (2*1*b+1+j) =
      observe ap (2*1*b+j)+observe ap (2*1*b+1+j)*(MLDSALayer.roots (126) b) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*1*b+j)-(MLDSALayer.roots (126) b)*observe ap (2*1*b+1+j) =
    observe ap (2*1*b+j)-observe ap (2*1*b+1+j)*(MLDSALayer.roots (126) b) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge 8380417 1 (2*1*b) (MLDSALayer.roots (126) b) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr 8380417 2 1 (2*1*b) (2*1*b+side*1)
  (root_7 b side) z (observe ap) (observe out) Hz).
exact H.
qed.

lemma root_7_0_0 :
  root_7 0 0 %% 8380417=1753 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 0) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_0_1 :
  root_7 0 1 %% 8380417=8378664 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 1) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_1_0 :
  root_7 1 0 %% 8380417=6444997 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 2) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_1_1 :
  root_7 1 1 %% 8380417=1935420 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 3) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_2_0 :
  root_7 2 0 %% 8380417=5720892 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 4) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_2_1 :
  root_7 2 1 %% 8380417=2659525 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 5) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_3_0 :
  root_7 3 0 %% 8380417=6924527 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 6) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_3_1 :
  root_7 3 1 %% 8380417=1455890 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 7) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_4_0 :
  root_7 4 0 %% 8380417=2660408 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 8) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_4_1 :
  root_7 4 1 %% 8380417=5720009 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 9) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_5_0 :
  root_7 5 0 %% 8380417=6600190 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 10) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_5_1 :
  root_7 5 1 %% 8380417=1780227 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 11) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_6_0 :
  root_7 6 0 %% 8380417=8321269 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 12) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_6_1 :
  root_7 6 1 %% 8380417=59148 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 13) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_7_0 :
  root_7 7 0 %% 8380417=2772600 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 14) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_7_1 :
  root_7 7 1 %% 8380417=5607817 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 15) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_8_0 :
  root_7 8 0 %% 8380417=1182243 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 16) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_8_1 :
  root_7 8 1 %% 8380417=7198174 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 17) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_9_0 :
  root_7 9 0 %% 8380417=87208 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 18) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_9_1 :
  root_7 9 1 %% 8380417=8293209 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 19) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_10_0 :
  root_7 10 0 %% 8380417=636927 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 20) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_10_1 :
  root_7 10 1 %% 8380417=7743490 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 21) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_11_0 :
  root_7 11 0 %% 8380417=4415111 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 22) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_11_1 :
  root_7 11 1 %% 8380417=3965306 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 23) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_12_0 :
  root_7 12 0 %% 8380417=4423672 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 24) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_12_1 :
  root_7 12 1 %% 8380417=3956745 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 25) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_13_0 :
  root_7 13 0 %% 8380417=6084020 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 26) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_13_1 :
  root_7 13 1 %% 8380417=2296397 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 27) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_14_0 :
  root_7 14 0 %% 8380417=5095502 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 28) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_14_1 :
  root_7 14 1 %% 8380417=3284915 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 29) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_15_0 :
  root_7 15 0 %% 8380417=4663471 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 30) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_15_1 :
  root_7 15 1 %% 8380417=3716946 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 31) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_16_0 :
  root_7 16 0 %% 8380417=8352605 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 32) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_16_1 :
  root_7 16 1 %% 8380417=27812 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 33) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_17_0 :
  root_7 17 0 %% 8380417=822541 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 34) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_17_1 :
  root_7 17 1 %% 8380417=7557876 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 35) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_18_0 :
  root_7 18 0 %% 8380417=1009365 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 36) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_18_1 :
  root_7 18 1 %% 8380417=7371052 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 37) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_19_0 :
  root_7 19 0 %% 8380417=5926272 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 38) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_19_1 :
  root_7 19 1 %% 8380417=2454145 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 39) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_20_0 :
  root_7 20 0 %% 8380417=6400920 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 40) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_20_1 :
  root_7 20 1 %% 8380417=1979497 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 41) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_21_0 :
  root_7 21 0 %% 8380417=1596822 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 42) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_21_1 :
  root_7 21 1 %% 8380417=6783595 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 43) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_22_0 :
  root_7 22 0 %% 8380417=4423473 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 44) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_22_1 :
  root_7 22 1 %% 8380417=3956944 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 45) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_23_0 :
  root_7 23 0 %% 8380417=4620952 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 46) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_23_1 :
  root_7 23 1 %% 8380417=3759465 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 47) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_24_0 :
  root_7 24 0 %% 8380417=6695264 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 48) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_24_1 :
  root_7 24 1 %% 8380417=1685153 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 49) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_25_0 :
  root_7 25 0 %% 8380417=4969849 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 50) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_25_1 :
  root_7 25 1 %% 8380417=3410568 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 51) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_26_0 :
  root_7 26 0 %% 8380417=2678278 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 52) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_26_1 :
  root_7 26 1 %% 8380417=5702139 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 53) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_27_0 :
  root_7 27 0 %% 8380417=4611469 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 54) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_27_1 :
  root_7 27 1 %% 8380417=3768948 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 55) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_28_0 :
  root_7 28 0 %% 8380417=4829411 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 56) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_28_1 :
  root_7 28 1 %% 8380417=3551006 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 57) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_29_0 :
  root_7 29 0 %% 8380417=635956 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 58) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_29_1 :
  root_7 29 1 %% 8380417=7744461 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 59) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_30_0 :
  root_7 30 0 %% 8380417=8129971 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 60) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_30_1 :
  root_7 30 1 %% 8380417=250446 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 61) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_31_0 :
  root_7 31 0 %% 8380417=5925040 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 62) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_31_1 :
  root_7 31 1 %% 8380417=2455377 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 63) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_32_0 :
  root_7 32 0 %% 8380417=4234153 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 64) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_32_1 :
  root_7 32 1 %% 8380417=4146264 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 65) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_33_0 :
  root_7 33 0 %% 8380417=6607829 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 66) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_33_1 :
  root_7 33 1 %% 8380417=1772588 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 67) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_34_0 :
  root_7 34 0 %% 8380417=2192938 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 68) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_34_1 :
  root_7 34 1 %% 8380417=6187479 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 69) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_35_0 :
  root_7 35 0 %% 8380417=6653329 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 70) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_35_1 :
  root_7 35 1 %% 8380417=1727088 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 71) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_36_0 :
  root_7 36 0 %% 8380417=2387513 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 72) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_36_1 :
  root_7 36 1 %% 8380417=5992904 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 73) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_37_0 :
  root_7 37 0 %% 8380417=4768667 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 74) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_37_1 :
  root_7 37 1 %% 8380417=3611750 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 75) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_38_0 :
  root_7 38 0 %% 8380417=8111961 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 76) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_38_1 :
  root_7 38 1 %% 8380417=268456 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 77) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_39_0 :
  root_7 39 0 %% 8380417=5199961 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 78) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_39_1 :
  root_7 39 1 %% 8380417=3180456 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 79) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_40_0 :
  root_7 40 0 %% 8380417=3747250 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 80) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_40_1 :
  root_7 40 1 %% 8380417=4633167 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 81) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_41_0 :
  root_7 41 0 %% 8380417=2296099 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 82) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_41_1 :
  root_7 41 1 %% 8380417=6084318 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 83) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_42_0 :
  root_7 42 0 %% 8380417=1239911 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 84) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_42_1 :
  root_7 42 1 %% 8380417=7140506 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 85) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_43_0 :
  root_7 43 0 %% 8380417=4541938 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 86) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_43_1 :
  root_7 43 1 %% 8380417=3838479 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 87) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_44_0 :
  root_7 44 0 %% 8380417=3195676 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 88) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_44_1 :
  root_7 44 1 %% 8380417=5184741 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 89) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_45_0 :
  root_7 45 0 %% 8380417=2642980 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 90) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_45_1 :
  root_7 45 1 %% 8380417=5737437 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 91) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_46_0 :
  root_7 46 0 %% 8380417=1254190 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 92) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_46_1 :
  root_7 46 1 %% 8380417=7126227 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 93) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_47_0 :
  root_7 47 0 %% 8380417=8368000 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 94) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_47_1 :
  root_7 47 1 %% 8380417=12417 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 95) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_48_0 :
  root_7 48 0 %% 8380417=2998219 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 96) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_48_1 :
  root_7 48 1 %% 8380417=5382198 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 97) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_49_0 :
  root_7 49 0 %% 8380417=141835 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 98) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_49_1 :
  root_7 49 1 %% 8380417=8238582 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 99) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_50_0 :
  root_7 50 0 %% 8380417=8291116 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 100) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_50_1 :
  root_7 50 1 %% 8380417=89301 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 101) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_51_0 :
  root_7 51 0 %% 8380417=2513018 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 102) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_51_1 :
  root_7 51 1 %% 8380417=5867399 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 103) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_52_0 :
  root_7 52 0 %% 8380417=7025525 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 104) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_52_1 :
  root_7 52 1 %% 8380417=1354892 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 105) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_53_0 :
  root_7 53 0 %% 8380417=613238 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 106) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_53_1 :
  root_7 53 1 %% 8380417=7767179 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 107) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_54_0 :
  root_7 54 0 %% 8380417=7070156 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 108) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_54_1 :
  root_7 54 1 %% 8380417=1310261 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 109) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_55_0 :
  root_7 55 0 %% 8380417=6161950 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 110) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_55_1 :
  root_7 55 1 %% 8380417=2218467 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 111) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_56_0 :
  root_7 56 0 %% 8380417=7921677 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 112) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_56_1 :
  root_7 56 1 %% 8380417=458740 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 113) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_57_0 :
  root_7 57 0 %% 8380417=6458423 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 114) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_57_1 :
  root_7 57 1 %% 8380417=1921994 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 115) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_58_0 :
  root_7 58 0 %% 8380417=4040196 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 116) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_58_1 :
  root_7 58 1 %% 8380417=4340221 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 117) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_59_0 :
  root_7 59 0 %% 8380417=4908348 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 118) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_59_1 :
  root_7 59 1 %% 8380417=3472069 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 119) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_60_0 :
  root_7 60 0 %% 8380417=2039144 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 120) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_60_1 :
  root_7 60 1 %% 8380417=6341273 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 121) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_61_0 :
  root_7 61 0 %% 8380417=6500539 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 122) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_61_1 :
  root_7 61 1 %% 8380417=1879878 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 123) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_62_0 :
  root_7 62 0 %% 8380417=7561656 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 124) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_62_1 :
  root_7 62 1 %% 8380417=818761 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 125) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_63_0 :
  root_7 63 0 %% 8380417=6201452 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 126) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_63_1 :
  root_7 63 1 %% 8380417=2178965 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 127) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_64_0 :
  root_7 64 0 %% 8380417=6757063 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 128) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_64_1 :
  root_7 64 1 %% 8380417=1623354 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 129) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_65_0 :
  root_7 65 0 %% 8380417=2105286 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 130) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_65_1 :
  root_7 65 1 %% 8380417=6275131 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 131) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_66_0 :
  root_7 66 0 %% 8380417=6006015 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 132) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_66_1 :
  root_7 66 1 %% 8380417=2374402 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 133) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_67_0 :
  root_7 67 0 %% 8380417=6346610 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 134) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_67_1 :
  root_7 67 1 %% 8380417=2033807 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 135) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_68_0 :
  root_7 68 0 %% 8380417=586241 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 136) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_68_1 :
  root_7 68 1 %% 8380417=7794176 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 137) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_69_0 :
  root_7 69 0 %% 8380417=7200804 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 138) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_69_1 :
  root_7 69 1 %% 8380417=1179613 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 139) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_70_0 :
  root_7 70 0 %% 8380417=527981 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 140) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_70_1 :
  root_7 70 1 %% 8380417=7852436 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 141) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_71_0 :
  root_7 71 0 %% 8380417=5637006 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 142) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_71_1 :
  root_7 71 1 %% 8380417=2743411 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 143) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_72_0 :
  root_7 72 0 %% 8380417=6903432 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 144) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_72_1 :
  root_7 72 1 %% 8380417=1476985 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 145) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_73_0 :
  root_7 73 0 %% 8380417=1994046 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 146) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_73_1 :
  root_7 73 1 %% 8380417=6386371 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 147) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_74_0 :
  root_7 74 0 %% 8380417=2491325 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 148) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_74_1 :
  root_7 74 1 %% 8380417=5889092 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 149) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_75_0 :
  root_7 75 0 %% 8380417=6987258 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 150) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_75_1 :
  root_7 75 1 %% 8380417=1393159 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 151) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_76_0 :
  root_7 76 0 %% 8380417=507927 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 152) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_76_1 :
  root_7 76 1 %% 8380417=7872490 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 153) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_77_0 :
  root_7 77 0 %% 8380417=7192532 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 154) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_77_1 :
  root_7 77 1 %% 8380417=1187885 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 155) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_78_0 :
  root_7 78 0 %% 8380417=7655613 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 156) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_78_1 :
  root_7 78 1 %% 8380417=724804 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 157) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_79_0 :
  root_7 79 0 %% 8380417=6545891 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 158) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_79_1 :
  root_7 79 1 %% 8380417=1834526 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 159) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_80_0 :
  root_7 80 0 %% 8380417=5346675 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 160) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_80_1 :
  root_7 80 1 %% 8380417=3033742 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 161) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_81_0 :
  root_7 81 0 %% 8380417=8041997 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 162) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_81_1 :
  root_7 81 1 %% 8380417=338420 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 163) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_82_0 :
  root_7 82 0 %% 8380417=2647994 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 164) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_82_1 :
  root_7 82 1 %% 8380417=5732423 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 165) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_83_0 :
  root_7 83 0 %% 8380417=3009748 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 166) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_83_1 :
  root_7 83 1 %% 8380417=5370669 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 167) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_84_0 :
  root_7 84 0 %% 8380417=5767564 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 168) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_84_1 :
  root_7 84 1 %% 8380417=2612853 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 169) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_85_0 :
  root_7 85 0 %% 8380417=4148469 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 170) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_85_1 :
  root_7 85 1 %% 8380417=4231948 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 171) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_86_0 :
  root_7 86 0 %% 8380417=749577 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 172) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_86_1 :
  root_7 86 1 %% 8380417=7630840 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 173) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_87_0 :
  root_7 87 0 %% 8380417=4357667 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 174) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_87_1 :
  root_7 87 1 %% 8380417=4022750 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 175) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_88_0 :
  root_7 88 0 %% 8380417=3980599 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 176) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_88_1 :
  root_7 88 1 %% 8380417=4399818 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 177) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_89_0 :
  root_7 89 0 %% 8380417=2569011 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 178) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_89_1 :
  root_7 89 1 %% 8380417=5811406 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 179) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_90_0 :
  root_7 90 0 %% 8380417=6764887 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 180) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_90_1 :
  root_7 90 1 %% 8380417=1615530 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 181) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_91_0 :
  root_7 91 0 %% 8380417=1723229 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 182) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_91_1 :
  root_7 91 1 %% 8380417=6657188 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 183) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_92_0 :
  root_7 92 0 %% 8380417=1665318 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 184) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_92_1 :
  root_7 92 1 %% 8380417=6715099 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 185) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_93_0 :
  root_7 93 0 %% 8380417=2028038 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 186) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_93_1 :
  root_7 93 1 %% 8380417=6352379 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 187) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_94_0 :
  root_7 94 0 %% 8380417=1163598 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 188) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_94_1 :
  root_7 94 1 %% 8380417=7216819 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 189) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_95_0 :
  root_7 95 0 %% 8380417=5011144 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 190) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_95_1 :
  root_7 95 1 %% 8380417=3369273 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 191) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_96_0 :
  root_7 96 0 %% 8380417=3994671 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 192) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_96_1 :
  root_7 96 1 %% 8380417=4385746 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 193) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_97_0 :
  root_7 97 0 %% 8380417=8368538 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 194) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_97_1 :
  root_7 97 1 %% 8380417=11879 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 195) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_98_0 :
  root_7 98 0 %% 8380417=7009900 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 196) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_98_1 :
  root_7 98 1 %% 8380417=1370517 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 197) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_99_0 :
  root_7 99 0 %% 8380417=3020393 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 198) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_99_1 :
  root_7 99 1 %% 8380417=5360024 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 199) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_100_0 :
  root_7 100 0 %% 8380417=3363542 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 200) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_100_1 :
  root_7 100 1 %% 8380417=5016875 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 201) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_101_0 :
  root_7 101 0 %% 8380417=214880 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 202) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_101_1 :
  root_7 101 1 %% 8380417=8165537 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 203) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_102_0 :
  root_7 102 0 %% 8380417=545376 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 204) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_102_1 :
  root_7 102 1 %% 8380417=7835041 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 205) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_103_0 :
  root_7 103 0 %% 8380417=7609976 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 206) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_103_1 :
  root_7 103 1 %% 8380417=770441 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 207) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_104_0 :
  root_7 104 0 %% 8380417=3105558 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 208) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_104_1 :
  root_7 104 1 %% 8380417=5274859 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 209) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_105_0 :
  root_7 105 0 %% 8380417=7277073 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 210) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_105_1 :
  root_7 105 1 %% 8380417=1103344 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 211) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_106_0 :
  root_7 106 0 %% 8380417=508145 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 212) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_106_1 :
  root_7 106 1 %% 8380417=7872272 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 213) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_107_0 :
  root_7 107 0 %% 8380417=7826699 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 214) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_107_1 :
  root_7 107 1 %% 8380417=553718 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 215) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_108_0 :
  root_7 108 0 %% 8380417=860144 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 216) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_108_1 :
  root_7 108 1 %% 8380417=7520273 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 217) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_109_0 :
  root_7 109 0 %% 8380417=3430436 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 218) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_109_1 :
  root_7 109 1 %% 8380417=4949981 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 219) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_110_0 :
  root_7 110 0 %% 8380417=140244 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 220) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_110_1 :
  root_7 110 1 %% 8380417=8240173 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 221) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_111_0 :
  root_7 111 0 %% 8380417=6866265 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 222) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_111_1 :
  root_7 111 1 %% 8380417=1514152 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 223) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_112_0 :
  root_7 112 0 %% 8380417=6195333 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 224) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_112_1 :
  root_7 112 1 %% 8380417=2185084 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 225) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_113_0 :
  root_7 113 0 %% 8380417=3123762 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 226) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_113_1 :
  root_7 113 1 %% 8380417=5256655 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 227) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_114_0 :
  root_7 114 0 %% 8380417=2358373 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 228) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_114_1 :
  root_7 114 1 %% 8380417=6022044 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 229) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_115_0 :
  root_7 115 0 %% 8380417=6187330 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 230) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_115_1 :
  root_7 115 1 %% 8380417=2193087 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 231) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_116_0 :
  root_7 116 0 %% 8380417=5365997 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 232) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_116_1 :
  root_7 116 1 %% 8380417=3014420 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 233) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_117_0 :
  root_7 117 0 %% 8380417=6663603 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 234) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_117_1 :
  root_7 117 1 %% 8380417=1716814 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 235) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_118_0 :
  root_7 118 0 %% 8380417=2926054 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 236) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_118_1 :
  root_7 118 1 %% 8380417=5454363 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 237) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_119_0 :
  root_7 119 0 %% 8380417=7987710 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 238) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_119_1 :
  root_7 119 1 %% 8380417=392707 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 239) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_120_0 :
  root_7 120 0 %% 8380417=8077412 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 240) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_120_1 :
  root_7 120 1 %% 8380417=303005 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 241) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_121_0 :
  root_7 121 0 %% 8380417=3531229 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 242) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_121_1 :
  root_7 121 1 %% 8380417=4849188 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 243) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_122_0 :
  root_7 122 0 %% 8380417=4405932 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 244) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_122_1 :
  root_7 122 1 %% 8380417=3974485 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 245) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_123_0 :
  root_7 123 0 %% 8380417=4606686 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 246) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_123_1 :
  root_7 123 1 %% 8380417=3773731 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 247) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_124_0 :
  root_7 124 0 %% 8380417=1900052 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 248) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_124_1 :
  root_7 124 1 %% 8380417=6480365 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 249) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_125_0 :
  root_7 125 0 %% 8380417=7598542 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 250) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_125_1 :
  root_7 125 1 %% 8380417=781875 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 251) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_126_0 :
  root_7 126 0 %% 8380417=1054478 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 252) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_126_1 :
  root_7 126 1 %% 8380417=7325939 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 253) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_127_0 :
  root_7 127 0 %% 8380417=7648983 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 254) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.
lemma root_7_127_1 :
  root_7 127 1 %% 8380417=731434 %% 8380417.
proof.
have H := congr1 (fun xs:int list => nth 0 xs 255) _ _ SourceComposition_MLDSA.source_child_row_7.
by move: H; rewrite /SourceComposition_MLDSA.tree_children_7 /root_7 /=.
qed.

lemma trace_stage_0 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances0.Layer0.Shared.stage (nth witness trace 0) (nth witness trace 1) 128 1 (MLDSALayer.roots (-1)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [H _]]]]. qed.

lemma trace_stage_1 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances1.Layer1.Shared.stage (nth witness trace 1) (nth witness trace 2) 64 2 (MLDSALayer.roots (0)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [H _]]]]]. qed.

lemma trace_stage_2 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances2.Layer2.Shared.stage (nth witness trace 2) (nth witness trace 3) 32 4 (MLDSALayer.roots (2)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [_ [H _]]]]]]. qed.

lemma trace_stage_3 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances3.Layer3.Shared.stage (nth witness trace 3) (nth witness trace 4) 16 8 (MLDSALayer.roots (6)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [_ [_ [H _]]]]]]]. qed.

lemma trace_stage_4 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances4.Layer4.Shared.stage (nth witness trace 4) (nth witness trace 5) 8 16 (MLDSALayer.roots (14)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]. qed.

lemma trace_stage_5 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances5.Layer5.Shared.stage (nth witness trace 5) (nth witness trace 6) 4 32 (MLDSALayer.roots (30)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]. qed.

lemma trace_stage_6 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances6.Layer6.Shared.stage (nth witness trace 6) (nth witness trace 7) 2 64 (MLDSALayer.roots (62)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]]. qed.

lemma trace_stage_7 (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => MLDSAFullInstances7.Layer7.Shared.stage (nth witness trace 7) (nth witness trace 8) 1 128 (MLDSALayer.roots (126)).
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [H _]]]]]]]]]]]. qed.

lemma trace_first (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => nth witness trace 0=ap.
proof. rewrite /SourceComposition_MLDSA.full_relation; by move=> [_ [H _]]. qed.

lemma final_output_congr (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => forall j, 0<=j<256 =>
  observe out j %% 8380417=observe (nth witness trace 8) j %% 8380417.
proof.
rewrite /SourceComposition_MLDSA.full_relation.
move=> [_ [_ [H _]]] j Hj; by rewrite H.
qed.

op final_bound (out:BArray1024.t) = MLDSAFullInstances7.Layer7.output_bound out.
lemma trace_bound (ap out:BArray1024.t) (trace:BArray1024.t list) :
  SourceComposition_MLDSA.full_relation ap trace out => final_bound out.
proof. rewrite /SourceComposition_MLDSA.full_relation /final_bound; by move=> [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ H]]]]]]]]]]]. qed.
