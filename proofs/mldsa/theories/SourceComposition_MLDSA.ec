(* Common tree-driven source composition. Source equivalence and local
   stage contracts are replayed support; no old whole correctness premise. *)
require import AllCore IntDiv List.
from Jasmin require import JWord JModel_x86.
require import BArray1024.
require import MLDSAFullInstances0.
require import MLDSAFullInstances1.
require import MLDSAFullInstances2.
require import MLDSAFullInstances3.
require import MLDSAFullInstances4.
require import MLDSAFullInstances5.
require import MLDSAFullInstances6.
require import MLDSAFullInstances7.
require import MLDSAFullView.
require MLDSAFullSource.

op tree_roots_0 : int list = [4808194].
lemma source_root_row_0 : map (MLDSALayer.roots (-1)) [0] = tree_roots_0.
proof.
rewrite /tree_roots_0 /=.
by rewrite MLDSAFullInstances0.layer0_root_0.
qed.

op tree_children_0 : int list = [4808194; 3572223].
lemma source_child_row_0 :
  [(MLDSALayer.roots (-1) 0) %% 8380417; (-(MLDSALayer.roots (-1) 0)) %% 8380417] = tree_children_0.
proof. by rewrite /tree_children_0 MLDSAFullInstances0.layer0_root_0 /=. qed.

op tree_roots_1 : int list = [3765607; 3761513].
lemma source_root_row_1 : map (MLDSALayer.roots (0)) [0; 1] = tree_roots_1.
proof.
rewrite /tree_roots_1 /=.
by rewrite MLDSAFullInstances1.layer1_root_0 MLDSAFullInstances1.layer1_root_1.
qed.

op tree_children_1 : int list = [3765607; 4614810; 3761513; 4618904].
lemma source_child_row_1 :
  [(MLDSALayer.roots (0) 0) %% 8380417; (-(MLDSALayer.roots (0) 0)) %% 8380417; (MLDSALayer.roots (0) 1) %% 8380417; (-(MLDSALayer.roots (0) 1)) %% 8380417] = tree_children_1.
proof. by rewrite /tree_children_1 MLDSAFullInstances1.layer1_root_0 MLDSAFullInstances1.layer1_root_1 /=. qed.

op tree_roots_2 : int list = [5178923; 5496691; 5234739; 5178987].
lemma source_root_row_2 : map (MLDSALayer.roots (2)) [0; 1; 2; 3] = tree_roots_2.
proof.
rewrite /tree_roots_2 /=.
by rewrite MLDSAFullInstances2.layer2_root_0 MLDSAFullInstances2.layer2_root_1 MLDSAFullInstances2.layer2_root_2 MLDSAFullInstances2.layer2_root_3.
qed.

op tree_children_2 : int list = [5178923; 3201494; 5496691; 2883726; 5234739; 3145678; 5178987; 3201430].
lemma source_child_row_2 :
  [(MLDSALayer.roots (2) 0) %% 8380417; (-(MLDSALayer.roots (2) 0)) %% 8380417; (MLDSALayer.roots (2) 1) %% 8380417; (-(MLDSALayer.roots (2) 1)) %% 8380417; (MLDSALayer.roots (2) 2) %% 8380417; (-(MLDSALayer.roots (2) 2)) %% 8380417; (MLDSALayer.roots (2) 3) %% 8380417; (-(MLDSALayer.roots (2) 3)) %% 8380417] = tree_children_2.
proof. by rewrite /tree_children_2 MLDSAFullInstances2.layer2_root_0 MLDSAFullInstances2.layer2_root_1 MLDSAFullInstances2.layer2_root_2 MLDSAFullInstances2.layer2_root_3 /=. qed.

op tree_roots_3 : int list = [7778734; 3542485; 2682288; 2129892; 3764867; 7375178; 557458; 7159240].
lemma source_root_row_3 : map (MLDSALayer.roots (6)) [0; 1; 2; 3; 4; 5; 6; 7] = tree_roots_3.
proof.
rewrite /tree_roots_3 /=.
by rewrite MLDSAFullInstances3.layer3_root_0 MLDSAFullInstances3.layer3_root_1 MLDSAFullInstances3.layer3_root_2 MLDSAFullInstances3.layer3_root_3 MLDSAFullInstances3.layer3_root_4 MLDSAFullInstances3.layer3_root_5 MLDSAFullInstances3.layer3_root_6 MLDSAFullInstances3.layer3_root_7.
qed.

op tree_children_3 : int list = [7778734; 601683; 3542485; 4837932; 2682288; 5698129; 2129892; 6250525; 3764867; 4615550; 7375178; 1005239; 557458; 7822959; 7159240; 1221177].
lemma source_child_row_3 :
  [(MLDSALayer.roots (6) 0) %% 8380417; (-(MLDSALayer.roots (6) 0)) %% 8380417; (MLDSALayer.roots (6) 1) %% 8380417; (-(MLDSALayer.roots (6) 1)) %% 8380417; (MLDSALayer.roots (6) 2) %% 8380417; (-(MLDSALayer.roots (6) 2)) %% 8380417; (MLDSALayer.roots (6) 3) %% 8380417; (-(MLDSALayer.roots (6) 3)) %% 8380417; (MLDSALayer.roots (6) 4) %% 8380417; (-(MLDSALayer.roots (6) 4)) %% 8380417; (MLDSALayer.roots (6) 5) %% 8380417; (-(MLDSALayer.roots (6) 5)) %% 8380417; (MLDSALayer.roots (6) 6) %% 8380417; (-(MLDSALayer.roots (6) 6)) %% 8380417; (MLDSALayer.roots (6) 7) %% 8380417; (-(MLDSALayer.roots (6) 7)) %% 8380417] = tree_children_3.
proof. by rewrite /tree_children_3 MLDSAFullInstances3.layer3_root_0 MLDSAFullInstances3.layer3_root_1 MLDSAFullInstances3.layer3_root_2 MLDSAFullInstances3.layer3_root_3 MLDSAFullInstances3.layer3_root_4 MLDSAFullInstances3.layer3_root_5 MLDSAFullInstances3.layer3_root_6 MLDSAFullInstances3.layer3_root_7 /=. qed.

op tree_roots_4 : int list = [5010068; 4317364; 2663378; 6705802; 4855975; 7946292; 676590; 7044481; 5152541; 1714295; 2453983; 1460718; 7737789; 4795319; 2815639; 2283733].
lemma source_root_row_4 : map (MLDSALayer.roots (14)) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15] = tree_roots_4.
proof.
rewrite /tree_roots_4 /=.
by rewrite MLDSAFullInstances4.layer4_root_0 MLDSAFullInstances4.layer4_root_1 MLDSAFullInstances4.layer4_root_2 MLDSAFullInstances4.layer4_root_3 MLDSAFullInstances4.layer4_root_4 MLDSAFullInstances4.layer4_root_5 MLDSAFullInstances4.layer4_root_6 MLDSAFullInstances4.layer4_root_7 MLDSAFullInstances4.layer4_root_8 MLDSAFullInstances4.layer4_root_9 MLDSAFullInstances4.layer4_root_10 MLDSAFullInstances4.layer4_root_11 MLDSAFullInstances4.layer4_root_12 MLDSAFullInstances4.layer4_root_13 MLDSAFullInstances4.layer4_root_14 MLDSAFullInstances4.layer4_root_15.
qed.

op tree_children_4 : int list = [5010068; 3370349; 4317364; 4063053; 2663378; 5717039; 6705802; 1674615; 4855975; 3524442; 7946292; 434125; 676590; 7703827; 7044481; 1335936; 5152541; 3227876; 1714295; 6666122; 2453983; 5926434; 1460718; 6919699; 7737789; 642628; 4795319; 3585098; 2815639; 5564778; 2283733; 6096684].
lemma source_child_row_4 :
  [(MLDSALayer.roots (14) 0) %% 8380417; (-(MLDSALayer.roots (14) 0)) %% 8380417; (MLDSALayer.roots (14) 1) %% 8380417; (-(MLDSALayer.roots (14) 1)) %% 8380417; (MLDSALayer.roots (14) 2) %% 8380417; (-(MLDSALayer.roots (14) 2)) %% 8380417; (MLDSALayer.roots (14) 3) %% 8380417; (-(MLDSALayer.roots (14) 3)) %% 8380417; (MLDSALayer.roots (14) 4) %% 8380417; (-(MLDSALayer.roots (14) 4)) %% 8380417; (MLDSALayer.roots (14) 5) %% 8380417; (-(MLDSALayer.roots (14) 5)) %% 8380417; (MLDSALayer.roots (14) 6) %% 8380417; (-(MLDSALayer.roots (14) 6)) %% 8380417; (MLDSALayer.roots (14) 7) %% 8380417; (-(MLDSALayer.roots (14) 7)) %% 8380417; (MLDSALayer.roots (14) 8) %% 8380417; (-(MLDSALayer.roots (14) 8)) %% 8380417; (MLDSALayer.roots (14) 9) %% 8380417; (-(MLDSALayer.roots (14) 9)) %% 8380417; (MLDSALayer.roots (14) 10) %% 8380417; (-(MLDSALayer.roots (14) 10)) %% 8380417; (MLDSALayer.roots (14) 11) %% 8380417; (-(MLDSALayer.roots (14) 11)) %% 8380417; (MLDSALayer.roots (14) 12) %% 8380417; (-(MLDSALayer.roots (14) 12)) %% 8380417; (MLDSALayer.roots (14) 13) %% 8380417; (-(MLDSALayer.roots (14) 13)) %% 8380417; (MLDSALayer.roots (14) 14) %% 8380417; (-(MLDSALayer.roots (14) 14)) %% 8380417; (MLDSALayer.roots (14) 15) %% 8380417; (-(MLDSALayer.roots (14) 15)) %% 8380417] = tree_children_4.
proof. by rewrite /tree_children_4 MLDSAFullInstances4.layer4_root_0 MLDSAFullInstances4.layer4_root_1 MLDSAFullInstances4.layer4_root_2 MLDSAFullInstances4.layer4_root_3 MLDSAFullInstances4.layer4_root_4 MLDSAFullInstances4.layer4_root_5 MLDSAFullInstances4.layer4_root_6 MLDSAFullInstances4.layer4_root_7 MLDSAFullInstances4.layer4_root_8 MLDSAFullInstances4.layer4_root_9 MLDSAFullInstances4.layer4_root_10 MLDSAFullInstances4.layer4_root_11 MLDSAFullInstances4.layer4_root_12 MLDSAFullInstances4.layer4_root_13 MLDSAFullInstances4.layer4_root_14 MLDSAFullInstances4.layer4_root_15 /=. qed.

op tree_roots_5 : int list = [3602218; 3182878; 2740543; 4793971; 5269599; 2101410; 3704823; 1159875; 394148; 928749; 1095468; 4874037; 2071829; 4361428; 3241972; 2156050; 3415069; 1759347; 7562881; 4805951; 3756790; 6444618; 6663429; 4430364; 5483103; 3192354; 556856; 3870317; 2917338; 1853806; 3345963; 1858416].
lemma source_root_row_5 : map (MLDSALayer.roots (30)) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31] = tree_roots_5.
proof.
rewrite /tree_roots_5 /=.
by rewrite MLDSAFullInstances5.layer5_root_0 MLDSAFullInstances5.layer5_root_1 MLDSAFullInstances5.layer5_root_2 MLDSAFullInstances5.layer5_root_3 MLDSAFullInstances5.layer5_root_4 MLDSAFullInstances5.layer5_root_5 MLDSAFullInstances5.layer5_root_6 MLDSAFullInstances5.layer5_root_7 MLDSAFullInstances5.layer5_root_8 MLDSAFullInstances5.layer5_root_9 MLDSAFullInstances5.layer5_root_10 MLDSAFullInstances5.layer5_root_11 MLDSAFullInstances5.layer5_root_12 MLDSAFullInstances5.layer5_root_13 MLDSAFullInstances5.layer5_root_14 MLDSAFullInstances5.layer5_root_15 MLDSAFullInstances5.layer5_root_16 MLDSAFullInstances5.layer5_root_17 MLDSAFullInstances5.layer5_root_18 MLDSAFullInstances5.layer5_root_19 MLDSAFullInstances5.layer5_root_20 MLDSAFullInstances5.layer5_root_21 MLDSAFullInstances5.layer5_root_22 MLDSAFullInstances5.layer5_root_23 MLDSAFullInstances5.layer5_root_24 MLDSAFullInstances5.layer5_root_25 MLDSAFullInstances5.layer5_root_26 MLDSAFullInstances5.layer5_root_27 MLDSAFullInstances5.layer5_root_28 MLDSAFullInstances5.layer5_root_29 MLDSAFullInstances5.layer5_root_30 MLDSAFullInstances5.layer5_root_31.
qed.

op tree_children_5 : int list = [3602218; 4778199; 3182878; 5197539; 2740543; 5639874; 4793971; 3586446; 5269599; 3110818; 2101410; 6279007; 3704823; 4675594; 1159875; 7220542; 394148; 7986269; 928749; 7451668; 1095468; 7284949; 4874037; 3506380; 2071829; 6308588; 4361428; 4018989; 3241972; 5138445; 2156050; 6224367; 3415069; 4965348; 1759347; 6621070; 7562881; 817536; 4805951; 3574466; 3756790; 4623627; 6444618; 1935799; 6663429; 1716988; 4430364; 3950053; 5483103; 2897314; 3192354; 5188063; 556856; 7823561; 3870317; 4510100; 2917338; 5463079; 1853806; 6526611; 3345963; 5034454; 1858416; 6522001].
lemma source_child_row_5 :
  [(MLDSALayer.roots (30) 0) %% 8380417; (-(MLDSALayer.roots (30) 0)) %% 8380417; (MLDSALayer.roots (30) 1) %% 8380417; (-(MLDSALayer.roots (30) 1)) %% 8380417; (MLDSALayer.roots (30) 2) %% 8380417; (-(MLDSALayer.roots (30) 2)) %% 8380417; (MLDSALayer.roots (30) 3) %% 8380417; (-(MLDSALayer.roots (30) 3)) %% 8380417; (MLDSALayer.roots (30) 4) %% 8380417; (-(MLDSALayer.roots (30) 4)) %% 8380417; (MLDSALayer.roots (30) 5) %% 8380417; (-(MLDSALayer.roots (30) 5)) %% 8380417; (MLDSALayer.roots (30) 6) %% 8380417; (-(MLDSALayer.roots (30) 6)) %% 8380417; (MLDSALayer.roots (30) 7) %% 8380417; (-(MLDSALayer.roots (30) 7)) %% 8380417; (MLDSALayer.roots (30) 8) %% 8380417; (-(MLDSALayer.roots (30) 8)) %% 8380417; (MLDSALayer.roots (30) 9) %% 8380417; (-(MLDSALayer.roots (30) 9)) %% 8380417; (MLDSALayer.roots (30) 10) %% 8380417; (-(MLDSALayer.roots (30) 10)) %% 8380417; (MLDSALayer.roots (30) 11) %% 8380417; (-(MLDSALayer.roots (30) 11)) %% 8380417; (MLDSALayer.roots (30) 12) %% 8380417; (-(MLDSALayer.roots (30) 12)) %% 8380417; (MLDSALayer.roots (30) 13) %% 8380417; (-(MLDSALayer.roots (30) 13)) %% 8380417; (MLDSALayer.roots (30) 14) %% 8380417; (-(MLDSALayer.roots (30) 14)) %% 8380417; (MLDSALayer.roots (30) 15) %% 8380417; (-(MLDSALayer.roots (30) 15)) %% 8380417; (MLDSALayer.roots (30) 16) %% 8380417; (-(MLDSALayer.roots (30) 16)) %% 8380417; (MLDSALayer.roots (30) 17) %% 8380417; (-(MLDSALayer.roots (30) 17)) %% 8380417; (MLDSALayer.roots (30) 18) %% 8380417; (-(MLDSALayer.roots (30) 18)) %% 8380417; (MLDSALayer.roots (30) 19) %% 8380417; (-(MLDSALayer.roots (30) 19)) %% 8380417; (MLDSALayer.roots (30) 20) %% 8380417; (-(MLDSALayer.roots (30) 20)) %% 8380417; (MLDSALayer.roots (30) 21) %% 8380417; (-(MLDSALayer.roots (30) 21)) %% 8380417; (MLDSALayer.roots (30) 22) %% 8380417; (-(MLDSALayer.roots (30) 22)) %% 8380417; (MLDSALayer.roots (30) 23) %% 8380417; (-(MLDSALayer.roots (30) 23)) %% 8380417; (MLDSALayer.roots (30) 24) %% 8380417; (-(MLDSALayer.roots (30) 24)) %% 8380417; (MLDSALayer.roots (30) 25) %% 8380417; (-(MLDSALayer.roots (30) 25)) %% 8380417; (MLDSALayer.roots (30) 26) %% 8380417; (-(MLDSALayer.roots (30) 26)) %% 8380417; (MLDSALayer.roots (30) 27) %% 8380417; (-(MLDSALayer.roots (30) 27)) %% 8380417; (MLDSALayer.roots (30) 28) %% 8380417; (-(MLDSALayer.roots (30) 28)) %% 8380417; (MLDSALayer.roots (30) 29) %% 8380417; (-(MLDSALayer.roots (30) 29)) %% 8380417; (MLDSALayer.roots (30) 30) %% 8380417; (-(MLDSALayer.roots (30) 30)) %% 8380417; (MLDSALayer.roots (30) 31) %% 8380417; (-(MLDSALayer.roots (30) 31)) %% 8380417] = tree_children_5.
proof. by rewrite /tree_children_5 MLDSAFullInstances5.layer5_root_0 MLDSAFullInstances5.layer5_root_1 MLDSAFullInstances5.layer5_root_2 MLDSAFullInstances5.layer5_root_3 MLDSAFullInstances5.layer5_root_4 MLDSAFullInstances5.layer5_root_5 MLDSAFullInstances5.layer5_root_6 MLDSAFullInstances5.layer5_root_7 MLDSAFullInstances5.layer5_root_8 MLDSAFullInstances5.layer5_root_9 MLDSAFullInstances5.layer5_root_10 MLDSAFullInstances5.layer5_root_11 MLDSAFullInstances5.layer5_root_12 MLDSAFullInstances5.layer5_root_13 MLDSAFullInstances5.layer5_root_14 MLDSAFullInstances5.layer5_root_15 MLDSAFullInstances5.layer5_root_16 MLDSAFullInstances5.layer5_root_17 MLDSAFullInstances5.layer5_root_18 MLDSAFullInstances5.layer5_root_19 MLDSAFullInstances5.layer5_root_20 MLDSAFullInstances5.layer5_root_21 MLDSAFullInstances5.layer5_root_22 MLDSAFullInstances5.layer5_root_23 MLDSAFullInstances5.layer5_root_24 MLDSAFullInstances5.layer5_root_25 MLDSAFullInstances5.layer5_root_26 MLDSAFullInstances5.layer5_root_27 MLDSAFullInstances5.layer5_root_28 MLDSAFullInstances5.layer5_root_29 MLDSAFullInstances5.layer5_root_30 MLDSAFullInstances5.layer5_root_31 /=. qed.

op tree_roots_6 : int list = [3073009; 1277625; 5744944; 3852015; 4183372; 5157610; 5258977; 8106357; 2508980; 2028118; 1937570; 4564692; 2811291; 5396636; 7270901; 4158088; 1528066; 482649; 1148858; 5418153; 7814814; 169688; 2462444; 5046034; 4213992; 4892034; 1987814; 5183169; 1736313; 235407; 5130263; 3258457; 5801164; 1787943; 5989328; 6125690; 3482206; 4197502; 7080401; 6018354; 7062739; 2461387; 3035980; 621164; 3901472; 7153756; 2925816; 3374250; 1356448; 5604662; 2683270; 5601629; 4912752; 2312838; 7727142; 7921254; 348812; 8052569; 1011223; 6026202; 4561790; 6458164; 6143691; 1744507].
lemma source_root_row_6 : map (MLDSALayer.roots (62)) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40; 41; 42; 43; 44; 45; 46; 47; 48; 49; 50; 51; 52; 53; 54; 55; 56; 57; 58; 59; 60; 61; 62; 63] = tree_roots_6.
proof.
rewrite /tree_roots_6 /=.
by rewrite MLDSAFullInstances6.layer6_root_0 MLDSAFullInstances6.layer6_root_1 MLDSAFullInstances6.layer6_root_2 MLDSAFullInstances6.layer6_root_3 MLDSAFullInstances6.layer6_root_4 MLDSAFullInstances6.layer6_root_5 MLDSAFullInstances6.layer6_root_6 MLDSAFullInstances6.layer6_root_7 MLDSAFullInstances6.layer6_root_8 MLDSAFullInstances6.layer6_root_9 MLDSAFullInstances6.layer6_root_10 MLDSAFullInstances6.layer6_root_11 MLDSAFullInstances6.layer6_root_12 MLDSAFullInstances6.layer6_root_13 MLDSAFullInstances6.layer6_root_14 MLDSAFullInstances6.layer6_root_15 MLDSAFullInstances6.layer6_root_16 MLDSAFullInstances6.layer6_root_17 MLDSAFullInstances6.layer6_root_18 MLDSAFullInstances6.layer6_root_19 MLDSAFullInstances6.layer6_root_20 MLDSAFullInstances6.layer6_root_21 MLDSAFullInstances6.layer6_root_22 MLDSAFullInstances6.layer6_root_23 MLDSAFullInstances6.layer6_root_24 MLDSAFullInstances6.layer6_root_25 MLDSAFullInstances6.layer6_root_26 MLDSAFullInstances6.layer6_root_27 MLDSAFullInstances6.layer6_root_28 MLDSAFullInstances6.layer6_root_29 MLDSAFullInstances6.layer6_root_30 MLDSAFullInstances6.layer6_root_31 MLDSAFullInstances6.layer6_root_32 MLDSAFullInstances6.layer6_root_33 MLDSAFullInstances6.layer6_root_34 MLDSAFullInstances6.layer6_root_35 MLDSAFullInstances6.layer6_root_36 MLDSAFullInstances6.layer6_root_37 MLDSAFullInstances6.layer6_root_38 MLDSAFullInstances6.layer6_root_39 MLDSAFullInstances6.layer6_root_40 MLDSAFullInstances6.layer6_root_41 MLDSAFullInstances6.layer6_root_42 MLDSAFullInstances6.layer6_root_43 MLDSAFullInstances6.layer6_root_44 MLDSAFullInstances6.layer6_root_45 MLDSAFullInstances6.layer6_root_46 MLDSAFullInstances6.layer6_root_47 MLDSAFullInstances6.layer6_root_48 MLDSAFullInstances6.layer6_root_49 MLDSAFullInstances6.layer6_root_50 MLDSAFullInstances6.layer6_root_51 MLDSAFullInstances6.layer6_root_52 MLDSAFullInstances6.layer6_root_53 MLDSAFullInstances6.layer6_root_54 MLDSAFullInstances6.layer6_root_55 MLDSAFullInstances6.layer6_root_56 MLDSAFullInstances6.layer6_root_57 MLDSAFullInstances6.layer6_root_58 MLDSAFullInstances6.layer6_root_59 MLDSAFullInstances6.layer6_root_60 MLDSAFullInstances6.layer6_root_61 MLDSAFullInstances6.layer6_root_62 MLDSAFullInstances6.layer6_root_63.
qed.

op tree_children_6 : int list = [3073009; 5307408; 1277625; 7102792; 5744944; 2635473; 3852015; 4528402; 4183372; 4197045; 5157610; 3222807; 5258977; 3121440; 8106357; 274060; 2508980; 5871437; 2028118; 6352299; 1937570; 6442847; 4564692; 3815725; 2811291; 5569126; 5396636; 2983781; 7270901; 1109516; 4158088; 4222329; 1528066; 6852351; 482649; 7897768; 1148858; 7231559; 5418153; 2962264; 7814814; 565603; 169688; 8210729; 2462444; 5917973; 5046034; 3334383; 4213992; 4166425; 4892034; 3488383; 1987814; 6392603; 5183169; 3197248; 1736313; 6644104; 235407; 8145010; 5130263; 3250154; 3258457; 5121960; 5801164; 2579253; 1787943; 6592474; 5989328; 2391089; 6125690; 2254727; 3482206; 4898211; 4197502; 4182915; 7080401; 1300016; 6018354; 2362063; 7062739; 1317678; 2461387; 5919030; 3035980; 5344437; 621164; 7759253; 3901472; 4478945; 7153756; 1226661; 2925816; 5454601; 3374250; 5006167; 1356448; 7023969; 5604662; 2775755; 2683270; 5697147; 5601629; 2778788; 4912752; 3467665; 2312838; 6067579; 7727142; 653275; 7921254; 459163; 348812; 8031605; 8052569; 327848; 1011223; 7369194; 6026202; 2354215; 4561790; 3818627; 6458164; 1922253; 6143691; 2236726; 1744507; 6635910].
lemma source_child_row_6 :
  [(MLDSALayer.roots (62) 0) %% 8380417; (-(MLDSALayer.roots (62) 0)) %% 8380417; (MLDSALayer.roots (62) 1) %% 8380417; (-(MLDSALayer.roots (62) 1)) %% 8380417; (MLDSALayer.roots (62) 2) %% 8380417; (-(MLDSALayer.roots (62) 2)) %% 8380417; (MLDSALayer.roots (62) 3) %% 8380417; (-(MLDSALayer.roots (62) 3)) %% 8380417; (MLDSALayer.roots (62) 4) %% 8380417; (-(MLDSALayer.roots (62) 4)) %% 8380417; (MLDSALayer.roots (62) 5) %% 8380417; (-(MLDSALayer.roots (62) 5)) %% 8380417; (MLDSALayer.roots (62) 6) %% 8380417; (-(MLDSALayer.roots (62) 6)) %% 8380417; (MLDSALayer.roots (62) 7) %% 8380417; (-(MLDSALayer.roots (62) 7)) %% 8380417; (MLDSALayer.roots (62) 8) %% 8380417; (-(MLDSALayer.roots (62) 8)) %% 8380417; (MLDSALayer.roots (62) 9) %% 8380417; (-(MLDSALayer.roots (62) 9)) %% 8380417; (MLDSALayer.roots (62) 10) %% 8380417; (-(MLDSALayer.roots (62) 10)) %% 8380417; (MLDSALayer.roots (62) 11) %% 8380417; (-(MLDSALayer.roots (62) 11)) %% 8380417; (MLDSALayer.roots (62) 12) %% 8380417; (-(MLDSALayer.roots (62) 12)) %% 8380417; (MLDSALayer.roots (62) 13) %% 8380417; (-(MLDSALayer.roots (62) 13)) %% 8380417; (MLDSALayer.roots (62) 14) %% 8380417; (-(MLDSALayer.roots (62) 14)) %% 8380417; (MLDSALayer.roots (62) 15) %% 8380417; (-(MLDSALayer.roots (62) 15)) %% 8380417; (MLDSALayer.roots (62) 16) %% 8380417; (-(MLDSALayer.roots (62) 16)) %% 8380417; (MLDSALayer.roots (62) 17) %% 8380417; (-(MLDSALayer.roots (62) 17)) %% 8380417; (MLDSALayer.roots (62) 18) %% 8380417; (-(MLDSALayer.roots (62) 18)) %% 8380417; (MLDSALayer.roots (62) 19) %% 8380417; (-(MLDSALayer.roots (62) 19)) %% 8380417; (MLDSALayer.roots (62) 20) %% 8380417; (-(MLDSALayer.roots (62) 20)) %% 8380417; (MLDSALayer.roots (62) 21) %% 8380417; (-(MLDSALayer.roots (62) 21)) %% 8380417; (MLDSALayer.roots (62) 22) %% 8380417; (-(MLDSALayer.roots (62) 22)) %% 8380417; (MLDSALayer.roots (62) 23) %% 8380417; (-(MLDSALayer.roots (62) 23)) %% 8380417; (MLDSALayer.roots (62) 24) %% 8380417; (-(MLDSALayer.roots (62) 24)) %% 8380417; (MLDSALayer.roots (62) 25) %% 8380417; (-(MLDSALayer.roots (62) 25)) %% 8380417; (MLDSALayer.roots (62) 26) %% 8380417; (-(MLDSALayer.roots (62) 26)) %% 8380417; (MLDSALayer.roots (62) 27) %% 8380417; (-(MLDSALayer.roots (62) 27)) %% 8380417; (MLDSALayer.roots (62) 28) %% 8380417; (-(MLDSALayer.roots (62) 28)) %% 8380417; (MLDSALayer.roots (62) 29) %% 8380417; (-(MLDSALayer.roots (62) 29)) %% 8380417; (MLDSALayer.roots (62) 30) %% 8380417; (-(MLDSALayer.roots (62) 30)) %% 8380417; (MLDSALayer.roots (62) 31) %% 8380417; (-(MLDSALayer.roots (62) 31)) %% 8380417; (MLDSALayer.roots (62) 32) %% 8380417; (-(MLDSALayer.roots (62) 32)) %% 8380417; (MLDSALayer.roots (62) 33) %% 8380417; (-(MLDSALayer.roots (62) 33)) %% 8380417; (MLDSALayer.roots (62) 34) %% 8380417; (-(MLDSALayer.roots (62) 34)) %% 8380417; (MLDSALayer.roots (62) 35) %% 8380417; (-(MLDSALayer.roots (62) 35)) %% 8380417; (MLDSALayer.roots (62) 36) %% 8380417; (-(MLDSALayer.roots (62) 36)) %% 8380417; (MLDSALayer.roots (62) 37) %% 8380417; (-(MLDSALayer.roots (62) 37)) %% 8380417; (MLDSALayer.roots (62) 38) %% 8380417; (-(MLDSALayer.roots (62) 38)) %% 8380417; (MLDSALayer.roots (62) 39) %% 8380417; (-(MLDSALayer.roots (62) 39)) %% 8380417; (MLDSALayer.roots (62) 40) %% 8380417; (-(MLDSALayer.roots (62) 40)) %% 8380417; (MLDSALayer.roots (62) 41) %% 8380417; (-(MLDSALayer.roots (62) 41)) %% 8380417; (MLDSALayer.roots (62) 42) %% 8380417; (-(MLDSALayer.roots (62) 42)) %% 8380417; (MLDSALayer.roots (62) 43) %% 8380417; (-(MLDSALayer.roots (62) 43)) %% 8380417; (MLDSALayer.roots (62) 44) %% 8380417; (-(MLDSALayer.roots (62) 44)) %% 8380417; (MLDSALayer.roots (62) 45) %% 8380417; (-(MLDSALayer.roots (62) 45)) %% 8380417; (MLDSALayer.roots (62) 46) %% 8380417; (-(MLDSALayer.roots (62) 46)) %% 8380417; (MLDSALayer.roots (62) 47) %% 8380417; (-(MLDSALayer.roots (62) 47)) %% 8380417; (MLDSALayer.roots (62) 48) %% 8380417; (-(MLDSALayer.roots (62) 48)) %% 8380417; (MLDSALayer.roots (62) 49) %% 8380417; (-(MLDSALayer.roots (62) 49)) %% 8380417; (MLDSALayer.roots (62) 50) %% 8380417; (-(MLDSALayer.roots (62) 50)) %% 8380417; (MLDSALayer.roots (62) 51) %% 8380417; (-(MLDSALayer.roots (62) 51)) %% 8380417; (MLDSALayer.roots (62) 52) %% 8380417; (-(MLDSALayer.roots (62) 52)) %% 8380417; (MLDSALayer.roots (62) 53) %% 8380417; (-(MLDSALayer.roots (62) 53)) %% 8380417; (MLDSALayer.roots (62) 54) %% 8380417; (-(MLDSALayer.roots (62) 54)) %% 8380417; (MLDSALayer.roots (62) 55) %% 8380417; (-(MLDSALayer.roots (62) 55)) %% 8380417; (MLDSALayer.roots (62) 56) %% 8380417; (-(MLDSALayer.roots (62) 56)) %% 8380417; (MLDSALayer.roots (62) 57) %% 8380417; (-(MLDSALayer.roots (62) 57)) %% 8380417; (MLDSALayer.roots (62) 58) %% 8380417; (-(MLDSALayer.roots (62) 58)) %% 8380417; (MLDSALayer.roots (62) 59) %% 8380417; (-(MLDSALayer.roots (62) 59)) %% 8380417; (MLDSALayer.roots (62) 60) %% 8380417; (-(MLDSALayer.roots (62) 60)) %% 8380417; (MLDSALayer.roots (62) 61) %% 8380417; (-(MLDSALayer.roots (62) 61)) %% 8380417; (MLDSALayer.roots (62) 62) %% 8380417; (-(MLDSALayer.roots (62) 62)) %% 8380417; (MLDSALayer.roots (62) 63) %% 8380417; (-(MLDSALayer.roots (62) 63)) %% 8380417] = tree_children_6.
proof. by rewrite /tree_children_6 MLDSAFullInstances6.layer6_root_0 MLDSAFullInstances6.layer6_root_1 MLDSAFullInstances6.layer6_root_2 MLDSAFullInstances6.layer6_root_3 MLDSAFullInstances6.layer6_root_4 MLDSAFullInstances6.layer6_root_5 MLDSAFullInstances6.layer6_root_6 MLDSAFullInstances6.layer6_root_7 MLDSAFullInstances6.layer6_root_8 MLDSAFullInstances6.layer6_root_9 MLDSAFullInstances6.layer6_root_10 MLDSAFullInstances6.layer6_root_11 MLDSAFullInstances6.layer6_root_12 MLDSAFullInstances6.layer6_root_13 MLDSAFullInstances6.layer6_root_14 MLDSAFullInstances6.layer6_root_15 MLDSAFullInstances6.layer6_root_16 MLDSAFullInstances6.layer6_root_17 MLDSAFullInstances6.layer6_root_18 MLDSAFullInstances6.layer6_root_19 MLDSAFullInstances6.layer6_root_20 MLDSAFullInstances6.layer6_root_21 MLDSAFullInstances6.layer6_root_22 MLDSAFullInstances6.layer6_root_23 MLDSAFullInstances6.layer6_root_24 MLDSAFullInstances6.layer6_root_25 MLDSAFullInstances6.layer6_root_26 MLDSAFullInstances6.layer6_root_27 MLDSAFullInstances6.layer6_root_28 MLDSAFullInstances6.layer6_root_29 MLDSAFullInstances6.layer6_root_30 MLDSAFullInstances6.layer6_root_31 MLDSAFullInstances6.layer6_root_32 MLDSAFullInstances6.layer6_root_33 MLDSAFullInstances6.layer6_root_34 MLDSAFullInstances6.layer6_root_35 MLDSAFullInstances6.layer6_root_36 MLDSAFullInstances6.layer6_root_37 MLDSAFullInstances6.layer6_root_38 MLDSAFullInstances6.layer6_root_39 MLDSAFullInstances6.layer6_root_40 MLDSAFullInstances6.layer6_root_41 MLDSAFullInstances6.layer6_root_42 MLDSAFullInstances6.layer6_root_43 MLDSAFullInstances6.layer6_root_44 MLDSAFullInstances6.layer6_root_45 MLDSAFullInstances6.layer6_root_46 MLDSAFullInstances6.layer6_root_47 MLDSAFullInstances6.layer6_root_48 MLDSAFullInstances6.layer6_root_49 MLDSAFullInstances6.layer6_root_50 MLDSAFullInstances6.layer6_root_51 MLDSAFullInstances6.layer6_root_52 MLDSAFullInstances6.layer6_root_53 MLDSAFullInstances6.layer6_root_54 MLDSAFullInstances6.layer6_root_55 MLDSAFullInstances6.layer6_root_56 MLDSAFullInstances6.layer6_root_57 MLDSAFullInstances6.layer6_root_58 MLDSAFullInstances6.layer6_root_59 MLDSAFullInstances6.layer6_root_60 MLDSAFullInstances6.layer6_root_61 MLDSAFullInstances6.layer6_root_62 MLDSAFullInstances6.layer6_root_63 /=. qed.

op tree_roots_7 : int list = [1753; 6444997; 5720892; 6924527; 2660408; 6600190; 8321269; 2772600; 1182243; 87208; 636927; 4415111; 4423672; 6084020; 5095502; 4663471; 8352605; 822541; 1009365; 5926272; 6400920; 1596822; 4423473; 4620952; 6695264; 4969849; 2678278; 4611469; 4829411; 635956; 8129971; 5925040; 4234153; 6607829; 2192938; 6653329; 2387513; 4768667; 8111961; 5199961; 3747250; 2296099; 1239911; 4541938; 3195676; 2642980; 1254190; 8368000; 2998219; 141835; 8291116; 2513018; 7025525; 613238; 7070156; 6161950; 7921677; 6458423; 4040196; 4908348; 2039144; 6500539; 7561656; 6201452; 6757063; 2105286; 6006015; 6346610; 586241; 7200804; 527981; 5637006; 6903432; 1994046; 2491325; 6987258; 507927; 7192532; 7655613; 6545891; 5346675; 8041997; 2647994; 3009748; 5767564; 4148469; 749577; 4357667; 3980599; 2569011; 6764887; 1723229; 1665318; 2028038; 1163598; 5011144; 3994671; 8368538; 7009900; 3020393; 3363542; 214880; 545376; 7609976; 3105558; 7277073; 508145; 7826699; 860144; 3430436; 140244; 6866265; 6195333; 3123762; 2358373; 6187330; 5365997; 6663603; 2926054; 7987710; 8077412; 3531229; 4405932; 4606686; 1900052; 7598542; 1054478; 7648983].
lemma source_root_row_7 : map (MLDSALayer.roots (126)) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40; 41; 42; 43; 44; 45; 46; 47; 48; 49; 50; 51; 52; 53; 54; 55; 56; 57; 58; 59; 60; 61; 62; 63; 64; 65; 66; 67; 68; 69; 70; 71; 72; 73; 74; 75; 76; 77; 78; 79; 80; 81; 82; 83; 84; 85; 86; 87; 88; 89; 90; 91; 92; 93; 94; 95; 96; 97; 98; 99; 100; 101; 102; 103; 104; 105; 106; 107; 108; 109; 110; 111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 121; 122; 123; 124; 125; 126; 127] = tree_roots_7.
proof.
rewrite /tree_roots_7 /=.
by rewrite MLDSAFullInstances7.layer7_root_0 MLDSAFullInstances7.layer7_root_1 MLDSAFullInstances7.layer7_root_2 MLDSAFullInstances7.layer7_root_3 MLDSAFullInstances7.layer7_root_4 MLDSAFullInstances7.layer7_root_5 MLDSAFullInstances7.layer7_root_6 MLDSAFullInstances7.layer7_root_7 MLDSAFullInstances7.layer7_root_8 MLDSAFullInstances7.layer7_root_9 MLDSAFullInstances7.layer7_root_10 MLDSAFullInstances7.layer7_root_11 MLDSAFullInstances7.layer7_root_12 MLDSAFullInstances7.layer7_root_13 MLDSAFullInstances7.layer7_root_14 MLDSAFullInstances7.layer7_root_15 MLDSAFullInstances7.layer7_root_16 MLDSAFullInstances7.layer7_root_17 MLDSAFullInstances7.layer7_root_18 MLDSAFullInstances7.layer7_root_19 MLDSAFullInstances7.layer7_root_20 MLDSAFullInstances7.layer7_root_21 MLDSAFullInstances7.layer7_root_22 MLDSAFullInstances7.layer7_root_23 MLDSAFullInstances7.layer7_root_24 MLDSAFullInstances7.layer7_root_25 MLDSAFullInstances7.layer7_root_26 MLDSAFullInstances7.layer7_root_27 MLDSAFullInstances7.layer7_root_28 MLDSAFullInstances7.layer7_root_29 MLDSAFullInstances7.layer7_root_30 MLDSAFullInstances7.layer7_root_31 MLDSAFullInstances7.layer7_root_32 MLDSAFullInstances7.layer7_root_33 MLDSAFullInstances7.layer7_root_34 MLDSAFullInstances7.layer7_root_35 MLDSAFullInstances7.layer7_root_36 MLDSAFullInstances7.layer7_root_37 MLDSAFullInstances7.layer7_root_38 MLDSAFullInstances7.layer7_root_39 MLDSAFullInstances7.layer7_root_40 MLDSAFullInstances7.layer7_root_41 MLDSAFullInstances7.layer7_root_42 MLDSAFullInstances7.layer7_root_43 MLDSAFullInstances7.layer7_root_44 MLDSAFullInstances7.layer7_root_45 MLDSAFullInstances7.layer7_root_46 MLDSAFullInstances7.layer7_root_47 MLDSAFullInstances7.layer7_root_48 MLDSAFullInstances7.layer7_root_49 MLDSAFullInstances7.layer7_root_50 MLDSAFullInstances7.layer7_root_51 MLDSAFullInstances7.layer7_root_52 MLDSAFullInstances7.layer7_root_53 MLDSAFullInstances7.layer7_root_54 MLDSAFullInstances7.layer7_root_55 MLDSAFullInstances7.layer7_root_56 MLDSAFullInstances7.layer7_root_57 MLDSAFullInstances7.layer7_root_58 MLDSAFullInstances7.layer7_root_59 MLDSAFullInstances7.layer7_root_60 MLDSAFullInstances7.layer7_root_61 MLDSAFullInstances7.layer7_root_62 MLDSAFullInstances7.layer7_root_63 MLDSAFullInstances7.layer7_root_64 MLDSAFullInstances7.layer7_root_65 MLDSAFullInstances7.layer7_root_66 MLDSAFullInstances7.layer7_root_67 MLDSAFullInstances7.layer7_root_68 MLDSAFullInstances7.layer7_root_69 MLDSAFullInstances7.layer7_root_70 MLDSAFullInstances7.layer7_root_71 MLDSAFullInstances7.layer7_root_72 MLDSAFullInstances7.layer7_root_73 MLDSAFullInstances7.layer7_root_74 MLDSAFullInstances7.layer7_root_75 MLDSAFullInstances7.layer7_root_76 MLDSAFullInstances7.layer7_root_77 MLDSAFullInstances7.layer7_root_78 MLDSAFullInstances7.layer7_root_79 MLDSAFullInstances7.layer7_root_80 MLDSAFullInstances7.layer7_root_81 MLDSAFullInstances7.layer7_root_82 MLDSAFullInstances7.layer7_root_83 MLDSAFullInstances7.layer7_root_84 MLDSAFullInstances7.layer7_root_85 MLDSAFullInstances7.layer7_root_86 MLDSAFullInstances7.layer7_root_87 MLDSAFullInstances7.layer7_root_88 MLDSAFullInstances7.layer7_root_89 MLDSAFullInstances7.layer7_root_90 MLDSAFullInstances7.layer7_root_91 MLDSAFullInstances7.layer7_root_92 MLDSAFullInstances7.layer7_root_93 MLDSAFullInstances7.layer7_root_94 MLDSAFullInstances7.layer7_root_95 MLDSAFullInstances7.layer7_root_96 MLDSAFullInstances7.layer7_root_97 MLDSAFullInstances7.layer7_root_98 MLDSAFullInstances7.layer7_root_99 MLDSAFullInstances7.layer7_root_100 MLDSAFullInstances7.layer7_root_101 MLDSAFullInstances7.layer7_root_102 MLDSAFullInstances7.layer7_root_103 MLDSAFullInstances7.layer7_root_104 MLDSAFullInstances7.layer7_root_105 MLDSAFullInstances7.layer7_root_106 MLDSAFullInstances7.layer7_root_107 MLDSAFullInstances7.layer7_root_108 MLDSAFullInstances7.layer7_root_109 MLDSAFullInstances7.layer7_root_110 MLDSAFullInstances7.layer7_root_111 MLDSAFullInstances7.layer7_root_112 MLDSAFullInstances7.layer7_root_113 MLDSAFullInstances7.layer7_root_114 MLDSAFullInstances7.layer7_root_115 MLDSAFullInstances7.layer7_root_116 MLDSAFullInstances7.layer7_root_117 MLDSAFullInstances7.layer7_root_118 MLDSAFullInstances7.layer7_root_119 MLDSAFullInstances7.layer7_root_120 MLDSAFullInstances7.layer7_root_121 MLDSAFullInstances7.layer7_root_122 MLDSAFullInstances7.layer7_root_123 MLDSAFullInstances7.layer7_root_124 MLDSAFullInstances7.layer7_root_125 MLDSAFullInstances7.layer7_root_126 MLDSAFullInstances7.layer7_root_127.
qed.

op tree_children_7 : int list = [1753; 8378664; 6444997; 1935420; 5720892; 2659525; 6924527; 1455890; 2660408; 5720009; 6600190; 1780227; 8321269; 59148; 2772600; 5607817; 1182243; 7198174; 87208; 8293209; 636927; 7743490; 4415111; 3965306; 4423672; 3956745; 6084020; 2296397; 5095502; 3284915; 4663471; 3716946; 8352605; 27812; 822541; 7557876; 1009365; 7371052; 5926272; 2454145; 6400920; 1979497; 1596822; 6783595; 4423473; 3956944; 4620952; 3759465; 6695264; 1685153; 4969849; 3410568; 2678278; 5702139; 4611469; 3768948; 4829411; 3551006; 635956; 7744461; 8129971; 250446; 5925040; 2455377; 4234153; 4146264; 6607829; 1772588; 2192938; 6187479; 6653329; 1727088; 2387513; 5992904; 4768667; 3611750; 8111961; 268456; 5199961; 3180456; 3747250; 4633167; 2296099; 6084318; 1239911; 7140506; 4541938; 3838479; 3195676; 5184741; 2642980; 5737437; 1254190; 7126227; 8368000; 12417; 2998219; 5382198; 141835; 8238582; 8291116; 89301; 2513018; 5867399; 7025525; 1354892; 613238; 7767179; 7070156; 1310261; 6161950; 2218467; 7921677; 458740; 6458423; 1921994; 4040196; 4340221; 4908348; 3472069; 2039144; 6341273; 6500539; 1879878; 7561656; 818761; 6201452; 2178965; 6757063; 1623354; 2105286; 6275131; 6006015; 2374402; 6346610; 2033807; 586241; 7794176; 7200804; 1179613; 527981; 7852436; 5637006; 2743411; 6903432; 1476985; 1994046; 6386371; 2491325; 5889092; 6987258; 1393159; 507927; 7872490; 7192532; 1187885; 7655613; 724804; 6545891; 1834526; 5346675; 3033742; 8041997; 338420; 2647994; 5732423; 3009748; 5370669; 5767564; 2612853; 4148469; 4231948; 749577; 7630840; 4357667; 4022750; 3980599; 4399818; 2569011; 5811406; 6764887; 1615530; 1723229; 6657188; 1665318; 6715099; 2028038; 6352379; 1163598; 7216819; 5011144; 3369273; 3994671; 4385746; 8368538; 11879; 7009900; 1370517; 3020393; 5360024; 3363542; 5016875; 214880; 8165537; 545376; 7835041; 7609976; 770441; 3105558; 5274859; 7277073; 1103344; 508145; 7872272; 7826699; 553718; 860144; 7520273; 3430436; 4949981; 140244; 8240173; 6866265; 1514152; 6195333; 2185084; 3123762; 5256655; 2358373; 6022044; 6187330; 2193087; 5365997; 3014420; 6663603; 1716814; 2926054; 5454363; 7987710; 392707; 8077412; 303005; 3531229; 4849188; 4405932; 3974485; 4606686; 3773731; 1900052; 6480365; 7598542; 781875; 1054478; 7325939; 7648983; 731434].
lemma source_child_row_7 :
  [(MLDSALayer.roots (126) 0) %% 8380417; (-(MLDSALayer.roots (126) 0)) %% 8380417; (MLDSALayer.roots (126) 1) %% 8380417; (-(MLDSALayer.roots (126) 1)) %% 8380417; (MLDSALayer.roots (126) 2) %% 8380417; (-(MLDSALayer.roots (126) 2)) %% 8380417; (MLDSALayer.roots (126) 3) %% 8380417; (-(MLDSALayer.roots (126) 3)) %% 8380417; (MLDSALayer.roots (126) 4) %% 8380417; (-(MLDSALayer.roots (126) 4)) %% 8380417; (MLDSALayer.roots (126) 5) %% 8380417; (-(MLDSALayer.roots (126) 5)) %% 8380417; (MLDSALayer.roots (126) 6) %% 8380417; (-(MLDSALayer.roots (126) 6)) %% 8380417; (MLDSALayer.roots (126) 7) %% 8380417; (-(MLDSALayer.roots (126) 7)) %% 8380417; (MLDSALayer.roots (126) 8) %% 8380417; (-(MLDSALayer.roots (126) 8)) %% 8380417; (MLDSALayer.roots (126) 9) %% 8380417; (-(MLDSALayer.roots (126) 9)) %% 8380417; (MLDSALayer.roots (126) 10) %% 8380417; (-(MLDSALayer.roots (126) 10)) %% 8380417; (MLDSALayer.roots (126) 11) %% 8380417; (-(MLDSALayer.roots (126) 11)) %% 8380417; (MLDSALayer.roots (126) 12) %% 8380417; (-(MLDSALayer.roots (126) 12)) %% 8380417; (MLDSALayer.roots (126) 13) %% 8380417; (-(MLDSALayer.roots (126) 13)) %% 8380417; (MLDSALayer.roots (126) 14) %% 8380417; (-(MLDSALayer.roots (126) 14)) %% 8380417; (MLDSALayer.roots (126) 15) %% 8380417; (-(MLDSALayer.roots (126) 15)) %% 8380417; (MLDSALayer.roots (126) 16) %% 8380417; (-(MLDSALayer.roots (126) 16)) %% 8380417; (MLDSALayer.roots (126) 17) %% 8380417; (-(MLDSALayer.roots (126) 17)) %% 8380417; (MLDSALayer.roots (126) 18) %% 8380417; (-(MLDSALayer.roots (126) 18)) %% 8380417; (MLDSALayer.roots (126) 19) %% 8380417; (-(MLDSALayer.roots (126) 19)) %% 8380417; (MLDSALayer.roots (126) 20) %% 8380417; (-(MLDSALayer.roots (126) 20)) %% 8380417; (MLDSALayer.roots (126) 21) %% 8380417; (-(MLDSALayer.roots (126) 21)) %% 8380417; (MLDSALayer.roots (126) 22) %% 8380417; (-(MLDSALayer.roots (126) 22)) %% 8380417; (MLDSALayer.roots (126) 23) %% 8380417; (-(MLDSALayer.roots (126) 23)) %% 8380417; (MLDSALayer.roots (126) 24) %% 8380417; (-(MLDSALayer.roots (126) 24)) %% 8380417; (MLDSALayer.roots (126) 25) %% 8380417; (-(MLDSALayer.roots (126) 25)) %% 8380417; (MLDSALayer.roots (126) 26) %% 8380417; (-(MLDSALayer.roots (126) 26)) %% 8380417; (MLDSALayer.roots (126) 27) %% 8380417; (-(MLDSALayer.roots (126) 27)) %% 8380417; (MLDSALayer.roots (126) 28) %% 8380417; (-(MLDSALayer.roots (126) 28)) %% 8380417; (MLDSALayer.roots (126) 29) %% 8380417; (-(MLDSALayer.roots (126) 29)) %% 8380417; (MLDSALayer.roots (126) 30) %% 8380417; (-(MLDSALayer.roots (126) 30)) %% 8380417; (MLDSALayer.roots (126) 31) %% 8380417; (-(MLDSALayer.roots (126) 31)) %% 8380417; (MLDSALayer.roots (126) 32) %% 8380417; (-(MLDSALayer.roots (126) 32)) %% 8380417; (MLDSALayer.roots (126) 33) %% 8380417; (-(MLDSALayer.roots (126) 33)) %% 8380417; (MLDSALayer.roots (126) 34) %% 8380417; (-(MLDSALayer.roots (126) 34)) %% 8380417; (MLDSALayer.roots (126) 35) %% 8380417; (-(MLDSALayer.roots (126) 35)) %% 8380417; (MLDSALayer.roots (126) 36) %% 8380417; (-(MLDSALayer.roots (126) 36)) %% 8380417; (MLDSALayer.roots (126) 37) %% 8380417; (-(MLDSALayer.roots (126) 37)) %% 8380417; (MLDSALayer.roots (126) 38) %% 8380417; (-(MLDSALayer.roots (126) 38)) %% 8380417; (MLDSALayer.roots (126) 39) %% 8380417; (-(MLDSALayer.roots (126) 39)) %% 8380417; (MLDSALayer.roots (126) 40) %% 8380417; (-(MLDSALayer.roots (126) 40)) %% 8380417; (MLDSALayer.roots (126) 41) %% 8380417; (-(MLDSALayer.roots (126) 41)) %% 8380417; (MLDSALayer.roots (126) 42) %% 8380417; (-(MLDSALayer.roots (126) 42)) %% 8380417; (MLDSALayer.roots (126) 43) %% 8380417; (-(MLDSALayer.roots (126) 43)) %% 8380417; (MLDSALayer.roots (126) 44) %% 8380417; (-(MLDSALayer.roots (126) 44)) %% 8380417; (MLDSALayer.roots (126) 45) %% 8380417; (-(MLDSALayer.roots (126) 45)) %% 8380417; (MLDSALayer.roots (126) 46) %% 8380417; (-(MLDSALayer.roots (126) 46)) %% 8380417; (MLDSALayer.roots (126) 47) %% 8380417; (-(MLDSALayer.roots (126) 47)) %% 8380417; (MLDSALayer.roots (126) 48) %% 8380417; (-(MLDSALayer.roots (126) 48)) %% 8380417; (MLDSALayer.roots (126) 49) %% 8380417; (-(MLDSALayer.roots (126) 49)) %% 8380417; (MLDSALayer.roots (126) 50) %% 8380417; (-(MLDSALayer.roots (126) 50)) %% 8380417; (MLDSALayer.roots (126) 51) %% 8380417; (-(MLDSALayer.roots (126) 51)) %% 8380417; (MLDSALayer.roots (126) 52) %% 8380417; (-(MLDSALayer.roots (126) 52)) %% 8380417; (MLDSALayer.roots (126) 53) %% 8380417; (-(MLDSALayer.roots (126) 53)) %% 8380417; (MLDSALayer.roots (126) 54) %% 8380417; (-(MLDSALayer.roots (126) 54)) %% 8380417; (MLDSALayer.roots (126) 55) %% 8380417; (-(MLDSALayer.roots (126) 55)) %% 8380417; (MLDSALayer.roots (126) 56) %% 8380417; (-(MLDSALayer.roots (126) 56)) %% 8380417; (MLDSALayer.roots (126) 57) %% 8380417; (-(MLDSALayer.roots (126) 57)) %% 8380417; (MLDSALayer.roots (126) 58) %% 8380417; (-(MLDSALayer.roots (126) 58)) %% 8380417; (MLDSALayer.roots (126) 59) %% 8380417; (-(MLDSALayer.roots (126) 59)) %% 8380417; (MLDSALayer.roots (126) 60) %% 8380417; (-(MLDSALayer.roots (126) 60)) %% 8380417; (MLDSALayer.roots (126) 61) %% 8380417; (-(MLDSALayer.roots (126) 61)) %% 8380417; (MLDSALayer.roots (126) 62) %% 8380417; (-(MLDSALayer.roots (126) 62)) %% 8380417; (MLDSALayer.roots (126) 63) %% 8380417; (-(MLDSALayer.roots (126) 63)) %% 8380417; (MLDSALayer.roots (126) 64) %% 8380417; (-(MLDSALayer.roots (126) 64)) %% 8380417; (MLDSALayer.roots (126) 65) %% 8380417; (-(MLDSALayer.roots (126) 65)) %% 8380417; (MLDSALayer.roots (126) 66) %% 8380417; (-(MLDSALayer.roots (126) 66)) %% 8380417; (MLDSALayer.roots (126) 67) %% 8380417; (-(MLDSALayer.roots (126) 67)) %% 8380417; (MLDSALayer.roots (126) 68) %% 8380417; (-(MLDSALayer.roots (126) 68)) %% 8380417; (MLDSALayer.roots (126) 69) %% 8380417; (-(MLDSALayer.roots (126) 69)) %% 8380417; (MLDSALayer.roots (126) 70) %% 8380417; (-(MLDSALayer.roots (126) 70)) %% 8380417; (MLDSALayer.roots (126) 71) %% 8380417; (-(MLDSALayer.roots (126) 71)) %% 8380417; (MLDSALayer.roots (126) 72) %% 8380417; (-(MLDSALayer.roots (126) 72)) %% 8380417; (MLDSALayer.roots (126) 73) %% 8380417; (-(MLDSALayer.roots (126) 73)) %% 8380417; (MLDSALayer.roots (126) 74) %% 8380417; (-(MLDSALayer.roots (126) 74)) %% 8380417; (MLDSALayer.roots (126) 75) %% 8380417; (-(MLDSALayer.roots (126) 75)) %% 8380417; (MLDSALayer.roots (126) 76) %% 8380417; (-(MLDSALayer.roots (126) 76)) %% 8380417; (MLDSALayer.roots (126) 77) %% 8380417; (-(MLDSALayer.roots (126) 77)) %% 8380417; (MLDSALayer.roots (126) 78) %% 8380417; (-(MLDSALayer.roots (126) 78)) %% 8380417; (MLDSALayer.roots (126) 79) %% 8380417; (-(MLDSALayer.roots (126) 79)) %% 8380417; (MLDSALayer.roots (126) 80) %% 8380417; (-(MLDSALayer.roots (126) 80)) %% 8380417; (MLDSALayer.roots (126) 81) %% 8380417; (-(MLDSALayer.roots (126) 81)) %% 8380417; (MLDSALayer.roots (126) 82) %% 8380417; (-(MLDSALayer.roots (126) 82)) %% 8380417; (MLDSALayer.roots (126) 83) %% 8380417; (-(MLDSALayer.roots (126) 83)) %% 8380417; (MLDSALayer.roots (126) 84) %% 8380417; (-(MLDSALayer.roots (126) 84)) %% 8380417; (MLDSALayer.roots (126) 85) %% 8380417; (-(MLDSALayer.roots (126) 85)) %% 8380417; (MLDSALayer.roots (126) 86) %% 8380417; (-(MLDSALayer.roots (126) 86)) %% 8380417; (MLDSALayer.roots (126) 87) %% 8380417; (-(MLDSALayer.roots (126) 87)) %% 8380417; (MLDSALayer.roots (126) 88) %% 8380417; (-(MLDSALayer.roots (126) 88)) %% 8380417; (MLDSALayer.roots (126) 89) %% 8380417; (-(MLDSALayer.roots (126) 89)) %% 8380417; (MLDSALayer.roots (126) 90) %% 8380417; (-(MLDSALayer.roots (126) 90)) %% 8380417; (MLDSALayer.roots (126) 91) %% 8380417; (-(MLDSALayer.roots (126) 91)) %% 8380417; (MLDSALayer.roots (126) 92) %% 8380417; (-(MLDSALayer.roots (126) 92)) %% 8380417; (MLDSALayer.roots (126) 93) %% 8380417; (-(MLDSALayer.roots (126) 93)) %% 8380417; (MLDSALayer.roots (126) 94) %% 8380417; (-(MLDSALayer.roots (126) 94)) %% 8380417; (MLDSALayer.roots (126) 95) %% 8380417; (-(MLDSALayer.roots (126) 95)) %% 8380417; (MLDSALayer.roots (126) 96) %% 8380417; (-(MLDSALayer.roots (126) 96)) %% 8380417; (MLDSALayer.roots (126) 97) %% 8380417; (-(MLDSALayer.roots (126) 97)) %% 8380417; (MLDSALayer.roots (126) 98) %% 8380417; (-(MLDSALayer.roots (126) 98)) %% 8380417; (MLDSALayer.roots (126) 99) %% 8380417; (-(MLDSALayer.roots (126) 99)) %% 8380417; (MLDSALayer.roots (126) 100) %% 8380417; (-(MLDSALayer.roots (126) 100)) %% 8380417; (MLDSALayer.roots (126) 101) %% 8380417; (-(MLDSALayer.roots (126) 101)) %% 8380417; (MLDSALayer.roots (126) 102) %% 8380417; (-(MLDSALayer.roots (126) 102)) %% 8380417; (MLDSALayer.roots (126) 103) %% 8380417; (-(MLDSALayer.roots (126) 103)) %% 8380417; (MLDSALayer.roots (126) 104) %% 8380417; (-(MLDSALayer.roots (126) 104)) %% 8380417; (MLDSALayer.roots (126) 105) %% 8380417; (-(MLDSALayer.roots (126) 105)) %% 8380417; (MLDSALayer.roots (126) 106) %% 8380417; (-(MLDSALayer.roots (126) 106)) %% 8380417; (MLDSALayer.roots (126) 107) %% 8380417; (-(MLDSALayer.roots (126) 107)) %% 8380417; (MLDSALayer.roots (126) 108) %% 8380417; (-(MLDSALayer.roots (126) 108)) %% 8380417; (MLDSALayer.roots (126) 109) %% 8380417; (-(MLDSALayer.roots (126) 109)) %% 8380417; (MLDSALayer.roots (126) 110) %% 8380417; (-(MLDSALayer.roots (126) 110)) %% 8380417; (MLDSALayer.roots (126) 111) %% 8380417; (-(MLDSALayer.roots (126) 111)) %% 8380417; (MLDSALayer.roots (126) 112) %% 8380417; (-(MLDSALayer.roots (126) 112)) %% 8380417; (MLDSALayer.roots (126) 113) %% 8380417; (-(MLDSALayer.roots (126) 113)) %% 8380417; (MLDSALayer.roots (126) 114) %% 8380417; (-(MLDSALayer.roots (126) 114)) %% 8380417; (MLDSALayer.roots (126) 115) %% 8380417; (-(MLDSALayer.roots (126) 115)) %% 8380417; (MLDSALayer.roots (126) 116) %% 8380417; (-(MLDSALayer.roots (126) 116)) %% 8380417; (MLDSALayer.roots (126) 117) %% 8380417; (-(MLDSALayer.roots (126) 117)) %% 8380417; (MLDSALayer.roots (126) 118) %% 8380417; (-(MLDSALayer.roots (126) 118)) %% 8380417; (MLDSALayer.roots (126) 119) %% 8380417; (-(MLDSALayer.roots (126) 119)) %% 8380417; (MLDSALayer.roots (126) 120) %% 8380417; (-(MLDSALayer.roots (126) 120)) %% 8380417; (MLDSALayer.roots (126) 121) %% 8380417; (-(MLDSALayer.roots (126) 121)) %% 8380417; (MLDSALayer.roots (126) 122) %% 8380417; (-(MLDSALayer.roots (126) 122)) %% 8380417; (MLDSALayer.roots (126) 123) %% 8380417; (-(MLDSALayer.roots (126) 123)) %% 8380417; (MLDSALayer.roots (126) 124) %% 8380417; (-(MLDSALayer.roots (126) 124)) %% 8380417; (MLDSALayer.roots (126) 125) %% 8380417; (-(MLDSALayer.roots (126) 125)) %% 8380417; (MLDSALayer.roots (126) 126) %% 8380417; (-(MLDSALayer.roots (126) 126)) %% 8380417; (MLDSALayer.roots (126) 127) %% 8380417; (-(MLDSALayer.roots (126) 127)) %% 8380417] = tree_children_7.
proof. by rewrite /tree_children_7 MLDSAFullInstances7.layer7_root_0 MLDSAFullInstances7.layer7_root_1 MLDSAFullInstances7.layer7_root_2 MLDSAFullInstances7.layer7_root_3 MLDSAFullInstances7.layer7_root_4 MLDSAFullInstances7.layer7_root_5 MLDSAFullInstances7.layer7_root_6 MLDSAFullInstances7.layer7_root_7 MLDSAFullInstances7.layer7_root_8 MLDSAFullInstances7.layer7_root_9 MLDSAFullInstances7.layer7_root_10 MLDSAFullInstances7.layer7_root_11 MLDSAFullInstances7.layer7_root_12 MLDSAFullInstances7.layer7_root_13 MLDSAFullInstances7.layer7_root_14 MLDSAFullInstances7.layer7_root_15 MLDSAFullInstances7.layer7_root_16 MLDSAFullInstances7.layer7_root_17 MLDSAFullInstances7.layer7_root_18 MLDSAFullInstances7.layer7_root_19 MLDSAFullInstances7.layer7_root_20 MLDSAFullInstances7.layer7_root_21 MLDSAFullInstances7.layer7_root_22 MLDSAFullInstances7.layer7_root_23 MLDSAFullInstances7.layer7_root_24 MLDSAFullInstances7.layer7_root_25 MLDSAFullInstances7.layer7_root_26 MLDSAFullInstances7.layer7_root_27 MLDSAFullInstances7.layer7_root_28 MLDSAFullInstances7.layer7_root_29 MLDSAFullInstances7.layer7_root_30 MLDSAFullInstances7.layer7_root_31 MLDSAFullInstances7.layer7_root_32 MLDSAFullInstances7.layer7_root_33 MLDSAFullInstances7.layer7_root_34 MLDSAFullInstances7.layer7_root_35 MLDSAFullInstances7.layer7_root_36 MLDSAFullInstances7.layer7_root_37 MLDSAFullInstances7.layer7_root_38 MLDSAFullInstances7.layer7_root_39 MLDSAFullInstances7.layer7_root_40 MLDSAFullInstances7.layer7_root_41 MLDSAFullInstances7.layer7_root_42 MLDSAFullInstances7.layer7_root_43 MLDSAFullInstances7.layer7_root_44 MLDSAFullInstances7.layer7_root_45 MLDSAFullInstances7.layer7_root_46 MLDSAFullInstances7.layer7_root_47 MLDSAFullInstances7.layer7_root_48 MLDSAFullInstances7.layer7_root_49 MLDSAFullInstances7.layer7_root_50 MLDSAFullInstances7.layer7_root_51 MLDSAFullInstances7.layer7_root_52 MLDSAFullInstances7.layer7_root_53 MLDSAFullInstances7.layer7_root_54 MLDSAFullInstances7.layer7_root_55 MLDSAFullInstances7.layer7_root_56 MLDSAFullInstances7.layer7_root_57 MLDSAFullInstances7.layer7_root_58 MLDSAFullInstances7.layer7_root_59 MLDSAFullInstances7.layer7_root_60 MLDSAFullInstances7.layer7_root_61 MLDSAFullInstances7.layer7_root_62 MLDSAFullInstances7.layer7_root_63 MLDSAFullInstances7.layer7_root_64 MLDSAFullInstances7.layer7_root_65 MLDSAFullInstances7.layer7_root_66 MLDSAFullInstances7.layer7_root_67 MLDSAFullInstances7.layer7_root_68 MLDSAFullInstances7.layer7_root_69 MLDSAFullInstances7.layer7_root_70 MLDSAFullInstances7.layer7_root_71 MLDSAFullInstances7.layer7_root_72 MLDSAFullInstances7.layer7_root_73 MLDSAFullInstances7.layer7_root_74 MLDSAFullInstances7.layer7_root_75 MLDSAFullInstances7.layer7_root_76 MLDSAFullInstances7.layer7_root_77 MLDSAFullInstances7.layer7_root_78 MLDSAFullInstances7.layer7_root_79 MLDSAFullInstances7.layer7_root_80 MLDSAFullInstances7.layer7_root_81 MLDSAFullInstances7.layer7_root_82 MLDSAFullInstances7.layer7_root_83 MLDSAFullInstances7.layer7_root_84 MLDSAFullInstances7.layer7_root_85 MLDSAFullInstances7.layer7_root_86 MLDSAFullInstances7.layer7_root_87 MLDSAFullInstances7.layer7_root_88 MLDSAFullInstances7.layer7_root_89 MLDSAFullInstances7.layer7_root_90 MLDSAFullInstances7.layer7_root_91 MLDSAFullInstances7.layer7_root_92 MLDSAFullInstances7.layer7_root_93 MLDSAFullInstances7.layer7_root_94 MLDSAFullInstances7.layer7_root_95 MLDSAFullInstances7.layer7_root_96 MLDSAFullInstances7.layer7_root_97 MLDSAFullInstances7.layer7_root_98 MLDSAFullInstances7.layer7_root_99 MLDSAFullInstances7.layer7_root_100 MLDSAFullInstances7.layer7_root_101 MLDSAFullInstances7.layer7_root_102 MLDSAFullInstances7.layer7_root_103 MLDSAFullInstances7.layer7_root_104 MLDSAFullInstances7.layer7_root_105 MLDSAFullInstances7.layer7_root_106 MLDSAFullInstances7.layer7_root_107 MLDSAFullInstances7.layer7_root_108 MLDSAFullInstances7.layer7_root_109 MLDSAFullInstances7.layer7_root_110 MLDSAFullInstances7.layer7_root_111 MLDSAFullInstances7.layer7_root_112 MLDSAFullInstances7.layer7_root_113 MLDSAFullInstances7.layer7_root_114 MLDSAFullInstances7.layer7_root_115 MLDSAFullInstances7.layer7_root_116 MLDSAFullInstances7.layer7_root_117 MLDSAFullInstances7.layer7_root_118 MLDSAFullInstances7.layer7_root_119 MLDSAFullInstances7.layer7_root_120 MLDSAFullInstances7.layer7_root_121 MLDSAFullInstances7.layer7_root_122 MLDSAFullInstances7.layer7_root_123 MLDSAFullInstances7.layer7_root_124 MLDSAFullInstances7.layer7_root_125 MLDSAFullInstances7.layer7_root_126 MLDSAFullInstances7.layer7_root_127 /=. qed.

(* CONTROL: HANDOFF_0 *)
lemma bound_seam_0 (a:BArray1024.t) :
  Layer0.output_bound a => Layer1.input_bound a.
proof.
by rewrite /Layer0.output_bound /Layer0.output_before
  /Layer0.bounded /Layer1.input_bound.
qed.

(* CONTROL: HANDOFF_1 *)
lemma bound_seam_1 (a:BArray1024.t) :
  Layer1.output_bound a => Layer2.input_bound a.
proof.
by rewrite /Layer1.output_bound /Layer1.output_before
  /Layer1.bounded /Layer2.input_bound.
qed.

(* CONTROL: HANDOFF_2 *)
lemma bound_seam_2 (a:BArray1024.t) :
  Layer2.output_bound a => Layer3.input_bound a.
proof.
by rewrite /Layer2.output_bound /Layer2.output_before
  /Layer2.bounded /Layer3.input_bound.
qed.

(* CONTROL: HANDOFF_3 *)
lemma bound_seam_3 (a:BArray1024.t) :
  Layer3.output_bound a => Layer4.input_bound a.
proof.
by rewrite /Layer3.output_bound /Layer3.output_before
  /Layer3.bounded /Layer4.input_bound.
qed.

(* CONTROL: HANDOFF_4 *)
lemma bound_seam_4 (a:BArray1024.t) :
  Layer4.output_bound a => Layer5.input_bound a.
proof.
by rewrite /Layer4.output_bound /Layer4.output_before
  /Layer4.bounded /Layer5.input_bound.
qed.

(* CONTROL: HANDOFF_5 *)
lemma bound_seam_5 (a:BArray1024.t) :
  Layer5.output_bound a => Layer6.input_bound a.
proof.
by rewrite /Layer5.output_bound /Layer5.output_before
  /Layer5.bounded /Layer6.input_bound.
qed.

(* CONTROL: HANDOFF_6 *)
lemma bound_seam_6 (a:BArray1024.t) :
  Layer6.output_bound a => Layer7.input_bound a.
proof.
by rewrite /Layer6.output_bound /Layer6.output_before
  /Layer6.bounded /Layer7.input_bound.
qed.

(* CONTROL: POST_TRACE_LENGTH *)
op full_relation (ap:BArray1024.t) (trace:BArray1024.t list) (out:BArray1024.t) : bool =
  size trace = 9 /\
  nth witness trace 0 = ap /\
  nth witness trace 8 = out /\
  Layer0.Shared.stage (nth witness trace 0) (nth witness trace 1) 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage (nth witness trace 1) (nth witness trace 2) 64 2 (MLDSALayer.roots (0)) /\
  Layer2.Shared.stage (nth witness trace 2) (nth witness trace 3) 32 4 (MLDSALayer.roots (2)) /\
  Layer3.Shared.stage (nth witness trace 3) (nth witness trace 4) 16 8 (MLDSALayer.roots (6)) /\
  Layer4.Shared.stage (nth witness trace 4) (nth witness trace 5) 8 16 (MLDSALayer.roots (14)) /\
  Layer5.Shared.stage (nth witness trace 5) (nth witness trace 6) 4 32 (MLDSALayer.roots (30)) /\
  Layer6.Shared.stage (nth witness trace 6) (nth witness trace 7) 2 64 (MLDSALayer.roots (62)) /\
  Layer7.Shared.stage (nth witness trace 7) (nth witness trace 8) 1 128 (MLDSALayer.roots (126)) /\
  Layer7.output_bound out.

lemma full_functional (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [MLDSAFullView.full_trace : rp=ap ==> full_relation ap res.`1 res.`2 /\ res.`3=W64.of_int (254)].
proof.
move=> Hinput; proc.
seq 4 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer0.output_bound a1 /\
  rp=a1 /\
  counter=W64.of_int (0)).
+ wp; call (layer0_layer_functional ap Hinput); auto => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage a1 a2 64 2 (MLDSALayer.roots (0)) /\
  Layer1.output_bound a2 /\
  rp=a2 /\
  counter=W64.of_int (2)).
+ wp; ecall (layer1_layer_call a1); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage a1 a2 64 2 (MLDSALayer.roots (0)) /\
  Layer2.Shared.stage a2 a3 32 4 (MLDSALayer.roots (2)) /\
  Layer2.output_bound a3 /\
  rp=a3 /\
  counter=W64.of_int (6)).
+ wp; ecall (layer2_layer_call a2); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage a1 a2 64 2 (MLDSALayer.roots (0)) /\
  Layer2.Shared.stage a2 a3 32 4 (MLDSALayer.roots (2)) /\
  Layer3.Shared.stage a3 a4 16 8 (MLDSALayer.roots (6)) /\
  Layer3.output_bound a4 /\
  rp=a4 /\
  counter=W64.of_int (14)).
+ wp; ecall (layer3_layer_call a3); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage a1 a2 64 2 (MLDSALayer.roots (0)) /\
  Layer2.Shared.stage a2 a3 32 4 (MLDSALayer.roots (2)) /\
  Layer3.Shared.stage a3 a4 16 8 (MLDSALayer.roots (6)) /\
  Layer4.Shared.stage a4 a5 8 16 (MLDSALayer.roots (14)) /\
  Layer4.output_bound a5 /\
  rp=a5 /\
  counter=W64.of_int (30)).
+ wp; ecall (layer4_layer_call a4); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage a1 a2 64 2 (MLDSALayer.roots (0)) /\
  Layer2.Shared.stage a2 a3 32 4 (MLDSALayer.roots (2)) /\
  Layer3.Shared.stage a3 a4 16 8 (MLDSALayer.roots (6)) /\
  Layer4.Shared.stage a4 a5 8 16 (MLDSALayer.roots (14)) /\
  Layer5.Shared.stage a5 a6 4 32 (MLDSALayer.roots (30)) /\
  Layer5.output_bound a6 /\
  rp=a6 /\
  counter=W64.of_int (62)).
+ wp; ecall (layer5_layer_call a5); skip => />.
seq 2 : (a0=ap /\
  Layer0.Shared.stage a0 a1 128 1 (MLDSALayer.roots (-1)) /\
  Layer1.Shared.stage a1 a2 64 2 (MLDSALayer.roots (0)) /\
  Layer2.Shared.stage a2 a3 32 4 (MLDSALayer.roots (2)) /\
  Layer3.Shared.stage a3 a4 16 8 (MLDSALayer.roots (6)) /\
  Layer4.Shared.stage a4 a5 8 16 (MLDSALayer.roots (14)) /\
  Layer5.Shared.stage a5 a6 4 32 (MLDSALayer.roots (30)) /\
  Layer6.Shared.stage a6 a7 2 64 (MLDSALayer.roots (62)) /\
  Layer6.output_bound a7 /\
  rp=a7 /\
  counter=W64.of_int (126)).
+ wp; ecall (layer6_layer_call a6); skip => />.
ecall (layer7_layer_call a7).
skip => />.
qed.

lemma full_control_total :
  phoare [MLDSAFullView.full_trace : true ==> res.`3=W64.of_int (254)] = 1%r.
proof.
proc.
call (Layer7.layer_control_total 0 1 128 (126) _ _ _ _ _ _).
wp.
call (Layer6.layer_control_total 1 2 64 (62) _ _ _ _ _ _).
wp.
call (Layer5.layer_control_total 2 4 32 (30) _ _ _ _ _ _).
wp.
call (Layer4.layer_control_total 3 8 16 (14) _ _ _ _ _ _).
wp.
call (Layer3.layer_control_total 4 16 8 (6) _ _ _ _ _ _).
wp.
call (Layer2.layer_control_total 5 32 4 (2) _ _ _ _ _ _).
wp.
call (Layer1.layer_control_total 6 64 2 (0) _ _ _ _ _ _).
wp.
call (Layer0.layer_control_total 7 128 1 (-1) _ _ _ _ _ _).
wp.
auto => />.
qed.
lemma full_total (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [MLDSAFullView.full_trace : rp=ap ==> full_relation ap res.`1 res.`2 /\ res.`3=W64.of_int (254)] = 1%r.
proof.
move=> Hinput.
by conseq full_control_total (full_functional ap Hinput).
qed.

lemma full_result_functional (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  hoare [MLDSAFullView.full : rp=ap ==>
    exists trace, full_relation ap trace res].
proof.
move=> Hinput; proc.
call (full_functional ap Hinput).
skip => &hr Hrp; split; first exact Hrp.
move=> _ result [Hrel _].
by exists result.`1.
qed.

lemma full_result_total (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [MLDSAFullView.full : rp=ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hinput; proc.
call (full_total ap Hinput).
skip => &hr Hrp; split; first exact Hrp.
move=> _ result [Hrel _].
by exists result.`1.
qed.

lemma actual_source_staged_total (ap:BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [MLDSARefTarget.M.mldsa_ref_ntt : polynomial=ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hinput.
conseq MLDSAFullSource.actual_export_full_equiv
  (full_result_total ap Hinput) => />.
by exists ap.
qed.
