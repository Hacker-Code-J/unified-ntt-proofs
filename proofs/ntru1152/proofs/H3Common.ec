(* M22 H3 (ported by port_h3.py from M21 H2) adapter: buffer view, word indices and the zeta table of the H2
   translation (BArray2304 = 1152 signed 16-bit words). *)
require import AllCore IntDiv List Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3Arithmetic.
import Ring.IntID IntOrder.

op observe (a : BArray2304.t) (i : int) : int = W16.to_sint (BArray2304.get16 a i).

lemma get_set16 (a : BArray2304.t) (i j : int) (w : W16.t) :
  0 <= i < 1152 => BArray2304.get16 (BArray2304.set16 a i w) j = if i = j then w else BArray2304.get16 a j.
proof.
move=> Hi.
change (BArray2304.get16d (BArray2304.set16d a (2 * i) w) (2 * j) =
  if i = j then w else BArray2304.get16d a (2 * j)).
by rewrite BArray2304.get_set16E 1:/# 1:/#.
qed.

lemma uint_small (x : int) : 0 <= x < 18446744073709551616 => W64.to_uint (W64.of_int x) = x.
proof. by move=> Hx; rewrite W64.of_uintK modz_small. qed.

lemma w64_add (i : W64.t) (c : int) : 0 <= c => W64.to_uint i + c < 4096 =>
  W64.to_uint (i + W64.of_int c) = W64.to_uint i + c.
proof. move=> Hc Hi; rewrite W64.to_uintD_small uint_small //; smt(W64.to_uint_cmp). qed.

lemma w64_addw (i j : W64.t) : W64.to_uint i + W64.to_uint j < 4096 =>
  W64.to_uint (i + j) = W64.to_uint i + W64.to_uint j.
proof. move=> H; rewrite W64.to_uintD_small //; smt(W64.to_uint_cmp). qed.

lemma w64_inc (i : W64.t) : W64.to_uint i < 4096 => W64.to_uint (i + W64.one) = W64.to_uint i + 1.
proof.
move=> Hi.
have O : W64.to_uint W64.one = 1 by rewrite (_ : W64.one = W64.of_int 1) // W64.to_uint1.
have := W64.to_uintD_small i W64.one _; first by rewrite O; smt(W64.to_uint_cmp).
by rewrite O.
qed.

op zlist : W16.t list = [(W16.of_int (-147)); (W16.of_int (-1033)); (W16.of_int (-1265)); (W16.of_int 708); (W16.of_int 460); (W16.of_int 1265); (W16.of_int (-467)); (W16.of_int 727); (W16.of_int 556); (W16.of_int 1307); (W16.of_int (-773)); (W16.of_int (-161)); (W16.of_int 1200); (W16.of_int (-1612)); (W16.of_int 570); (W16.of_int 1529); (W16.of_int 1135); (W16.of_int (-556)); (W16.of_int 1120); (W16.of_int 298); (W16.of_int (-822)); (W16.of_int (-1556)); (W16.of_int (-93)); (W16.of_int 1463); (W16.of_int 532); (W16.of_int (-377)); (W16.of_int (-909)); (W16.of_int 58); (W16.of_int (-392)); (W16.of_int (-450)); (W16.of_int 1722); (W16.of_int 1236); (W16.of_int (-486)); (W16.of_int (-491)); (W16.of_int (-1569)); (W16.of_int (-1078)); (W16.of_int 36); (W16.of_int 1289); (W16.of_int (-1443)); (W16.of_int 1628); (W16.of_int 1664); (W16.of_int (-725)); (W16.of_int (-952)); (W16.of_int 99); (W16.of_int (-1020)); (W16.of_int 353); (W16.of_int (-599)); (W16.of_int 1119); (W16.of_int 592); (W16.of_int 839); (W16.of_int 1622); (W16.of_int 652); (W16.of_int 1244); (W16.of_int (-783)); (W16.of_int (-1085)); (W16.of_int (-726)); (W16.of_int 566); (W16.of_int (-284)); (W16.of_int (-1369)); (W16.of_int (-1292)); (W16.of_int 268); (W16.of_int (-391)); (W16.of_int 781); (W16.of_int (-172)); (W16.of_int 96); (W16.of_int (-1172)); (W16.of_int 211); (W16.of_int 737); (W16.of_int 473); (W16.of_int (-445)); (W16.of_int (-234)); (W16.of_int 264); (W16.of_int (-1536)); (W16.of_int 1467); (W16.of_int (-676)); (W16.of_int (-1542)); (W16.of_int (-170)); (W16.of_int 635); (W16.of_int (-705)); (W16.of_int (-1332)); (W16.of_int (-658)); (W16.of_int 831); (W16.of_int (-1712)); (W16.of_int 1311); (W16.of_int 1488); (W16.of_int (-881)); (W16.of_int 1087); (W16.of_int (-1315)); (W16.of_int 1245); (W16.of_int (-75)); (W16.of_int 791); (W16.of_int (-6)); (W16.of_int (-875)); (W16.of_int (-697)); (W16.of_int (-70)); (W16.of_int (-1162)); (W16.of_int 287); (W16.of_int (-767)); (W16.of_int (-945)); (W16.of_int 1598); (W16.of_int (-882)); (W16.of_int 1261); (W16.of_int 206); (W16.of_int 654); (W16.of_int (-1421)); (W16.of_int (-81)); (W16.of_int 716); (W16.of_int (-1251)); (W16.of_int 838); (W16.of_int (-1300)); (W16.of_int 1035); (W16.of_int (-104)); (W16.of_int 966); (W16.of_int (-558)); (W16.of_int (-61)); (W16.of_int (-1704)); (W16.of_int 404); (W16.of_int (-899)); (W16.of_int 862); (W16.of_int (-1593)); (W16.of_int (-1460)); (W16.of_int (-37)); (W16.of_int 1266); (W16.of_int 965); (W16.of_int (-1584)); (W16.of_int (-1404)); (W16.of_int (-265)); (W16.of_int (-942)); (W16.of_int 905); (W16.of_int 1195); (W16.of_int (-619)); (W16.of_int 787); (W16.of_int 118); (W16.of_int 576); (W16.of_int 286); (W16.of_int (-1475)); (W16.of_int (-194)); (W16.of_int 928); (W16.of_int 1229); (W16.of_int (-1032)); (W16.of_int 1608); (W16.of_int 1111); (W16.of_int (-1669)); (W16.of_int 642); (W16.of_int (-1323)); (W16.of_int 163); (W16.of_int 309); (W16.of_int 981); (W16.of_int (-557)); (W16.of_int (-258)); (W16.of_int 232); (W16.of_int (-1680)); (W16.of_int (-1657)); (W16.of_int (-1233)); (W16.of_int 144); (W16.of_int 1699); (W16.of_int 311); (W16.of_int (-1060)); (W16.of_int 578); (W16.of_int 1298); (W16.of_int (-403)); (W16.of_int 1607); (W16.of_int 1074); (W16.of_int (-148)); (W16.of_int 447); (W16.of_int (-1568)); (W16.of_int 1142); (W16.of_int (-402)); (W16.of_int (-1412)); (W16.of_int (-623)); (W16.of_int 855); (W16.of_int 365); (W16.of_int (-98)); (W16.of_int (-244)); (W16.of_int 407); (W16.of_int 1225); (W16.of_int 416); (W16.of_int 683); (W16.of_int (-105)); (W16.of_int 1714); (W16.of_int (-1019)); (W16.of_int 1061); (W16.of_int 1163); (W16.of_int 638); (W16.of_int 798); (W16.of_int 1493); (W16.of_int (-351)); (W16.of_int 396); (W16.of_int (-542)); (W16.of_int (-9)); (W16.of_int 1616); (W16.of_int (-139)); (W16.of_int (-987)); (W16.of_int (-482)); (W16.of_int 889); (W16.of_int 238); (W16.of_int (-1513)); (W16.of_int 466); (W16.of_int (-1089)); (W16.of_int (-101)); (W16.of_int 849); (W16.of_int (-426)); (W16.of_int 1589); (W16.of_int 1487); (W16.of_int 671); (W16.of_int 1459); (W16.of_int (-776)); (W16.of_int 255); (W16.of_int (-1014)); (W16.of_int 1144); (W16.of_int 472); (W16.of_int (-1153)); (W16.of_int (-325)); (W16.of_int 1519); (W16.of_int (-26)); (W16.of_int (-1123)); (W16.of_int 324); (W16.of_int 1230); (W16.of_int 1547); (W16.of_int (-593)); (W16.of_int (-428)); (W16.of_int 1192); (W16.of_int 1072); (W16.of_int (-1564)); (W16.of_int 688); (W16.of_int (-333)); (W16.of_int 1023); (W16.of_int (-1686)); (W16.of_int 841); (W16.of_int 824); (W16.of_int (-71)); (W16.of_int 1587); (W16.of_int 522); (W16.of_int (-323)); (W16.of_int 1148); (W16.of_int 389); (W16.of_int 1231); (W16.of_int 384); (W16.of_int 1343); (W16.of_int 169); (W16.of_int 628); (W16.of_int (-1329)); (W16.of_int (-1056)); (W16.of_int (-936)); (W16.of_int 24); (W16.of_int (-293)); (W16.of_int 1523); (W16.of_int (-300)); (W16.of_int (-1654)); (W16.of_int 891); (W16.of_int (-962)); (W16.of_int (-67)); (W16.of_int 179); (W16.of_int (-1177)); (W16.of_int 844); (W16.of_int (-509)); (W16.of_int (-1677)); (W16.of_int (-1565)); (W16.of_int (-549)); (W16.of_int (-1508)); (W16.of_int 1191); (W16.of_int (-280)); (W16.of_int (-43)); (W16.of_int 669); (W16.of_int (-746)); (W16.of_int 753); (W16.of_int 770); (W16.of_int (-1046)); (W16.of_int 1711); (W16.of_int 1438); (W16.of_int 690); (W16.of_int 1083); (W16.of_int 1062); (W16.of_int 1727); (W16.of_int (-883)); (W16.of_int 553); (W16.of_int 1670); (W16.of_int 66); (W16.of_int 825); (W16.of_int (-133)); (W16.of_int (-1586)); (W16.of_int 637); (W16.of_int (-680)); (W16.of_int (-917)); (W16.of_int 644); (W16.of_int (-372)); (W16.of_int (-1193)); (W16.of_int (-1136))].
op [opaque] ztab (i : int) : W16.t = nth W16.zero zlist i.

lemma ztab_eq (i : int) : 0 <= i < 288 => BArray576.get16 zETAS i = ztab i.
proof. by move=> Hi; rewrite /ztab BArray576.get16_of_list16. qed.

lemma zall : all (fun (w : W16.t) => -3457 < W16.to_sint w < 3457) zlist.
proof. by rewrite /zlist /= !W16.of_sintK /W16.smod. qed.

lemma ztab_range (i : int) : 0 <= i < 288 => -3457 < W16.to_sint (ztab i) < 3457.
proof.
move=> Hi.
have H := zall; rewrite allP in H.
apply (H (ztab i)); rewrite /ztab mem_nth.
by rewrite /zlist /=; smt().
qed.

op [opaque] ztable : BArray576.t = zETAS.
lemma ztable_eq : ztable = zETAS by rewrite /ztable.

lemma mod_room (x m n : int) : 0 < m => 0 <= x < n => x %% m = 0 => n %% m = 0 => x + m <= n.
proof.
move=> Hm Hx Hxm Hnm.
have Ex : x = m * (x %/ m) by smt(divz_eq).
have En : n = m * (n %/ m) by smt(divz_eq).
have Hlt : x %/ m < n %/ m.
+ by apply (ltr_pmul2l m); smt().
have : m * (x %/ m + 1) <= m * (n %/ m) by apply ler_wpmul2l; smt().
smt().
qed.
