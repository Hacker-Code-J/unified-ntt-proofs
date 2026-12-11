require import AllCore IntDiv CoreMap List Distr.

from Jasmin require import JModel_x86.

import SLH64.

require import BArray1024.

abbrev zETAS_TIMES_MONTGOMERY_R =
(BArray1024.of_list32
[(W32.of_int 25847); (W32.of_int (-2608894)); (W32.of_int (-518909));
(W32.of_int 237124); (W32.of_int (-777960)); (W32.of_int (-876248));
(W32.of_int 466468); (W32.of_int 1826347); (W32.of_int 2353451);
(W32.of_int (-359251)); (W32.of_int (-2091905)); (W32.of_int 3119733);
(W32.of_int (-2884855)); (W32.of_int 3111497); (W32.of_int 2680103);
(W32.of_int 2725464); (W32.of_int 1024112); (W32.of_int (-1079900));
(W32.of_int 3585928); (W32.of_int (-549488)); (W32.of_int (-1119584));
(W32.of_int 2619752); (W32.of_int (-2108549)); (W32.of_int (-2118186));
(W32.of_int (-3859737)); (W32.of_int (-1399561)); (W32.of_int (-3277672));
(W32.of_int 1757237); (W32.of_int (-19422)); (W32.of_int 4010497);
(W32.of_int 280005); (W32.of_int 2706023); (W32.of_int 95776);
(W32.of_int 3077325); (W32.of_int 3530437); (W32.of_int (-1661693));
(W32.of_int (-3592148)); (W32.of_int (-2537516)); (W32.of_int 3915439);
(W32.of_int (-3861115)); (W32.of_int (-3043716)); (W32.of_int 3574422);
(W32.of_int (-2867647)); (W32.of_int 3539968); (W32.of_int (-300467));
(W32.of_int 2348700); (W32.of_int (-539299)); (W32.of_int (-1699267));
(W32.of_int (-1643818)); (W32.of_int 3505694); (W32.of_int (-3821735));
(W32.of_int 3507263); (W32.of_int (-2140649)); (W32.of_int (-1600420));
(W32.of_int 3699596); (W32.of_int 811944); (W32.of_int 531354);
(W32.of_int 954230); (W32.of_int 3881043); (W32.of_int 3900724);
(W32.of_int (-2556880)); (W32.of_int 2071892); (W32.of_int (-2797779));
(W32.of_int (-3930395)); (W32.of_int (-1528703)); (W32.of_int (-3677745));
(W32.of_int (-3041255)); (W32.of_int (-1452451)); (W32.of_int 3475950);
(W32.of_int 2176455); (W32.of_int (-1585221)); (W32.of_int (-1257611));
(W32.of_int 1939314); (W32.of_int (-4083598)); (W32.of_int (-1000202));
(W32.of_int (-3190144)); (W32.of_int (-3157330)); (W32.of_int (-3632928));
(W32.of_int 126922); (W32.of_int 3412210); (W32.of_int (-983419));
(W32.of_int 2147896); (W32.of_int 2715295); (W32.of_int (-2967645));
(W32.of_int (-3693493)); (W32.of_int (-411027)); (W32.of_int (-2477047));
(W32.of_int (-671102)); (W32.of_int (-1228525)); (W32.of_int (-22981));
(W32.of_int (-1308169)); (W32.of_int (-381987)); (W32.of_int 1349076);
(W32.of_int 1852771); (W32.of_int (-1430430)); (W32.of_int (-3343383));
(W32.of_int 264944); (W32.of_int 508951); (W32.of_int 3097992);
(W32.of_int 44288); (W32.of_int (-1100098)); (W32.of_int 904516);
(W32.of_int 3958618); (W32.of_int (-3724342)); (W32.of_int (-8578));
(W32.of_int 1653064); (W32.of_int (-3249728)); (W32.of_int 2389356);
(W32.of_int (-210977)); (W32.of_int 759969); (W32.of_int (-1316856));
(W32.of_int 189548); (W32.of_int (-3553272)); (W32.of_int 3159746);
(W32.of_int (-1851402)); (W32.of_int (-2409325)); (W32.of_int (-177440));
(W32.of_int 1315589); (W32.of_int 1341330); (W32.of_int 1285669);
(W32.of_int (-1584928)); (W32.of_int (-812732)); (W32.of_int (-1439742));
(W32.of_int (-3019102)); (W32.of_int (-3881060)); (W32.of_int (-3628969));
(W32.of_int 3839961); (W32.of_int 2091667); (W32.of_int 3407706);
(W32.of_int 2316500); (W32.of_int 3817976); (W32.of_int (-3342478));
(W32.of_int 2244091); (W32.of_int (-2446433)); (W32.of_int (-3562462));
(W32.of_int 266997); (W32.of_int 2434439); (W32.of_int (-1235728));
(W32.of_int 3513181); (W32.of_int (-3520352)); (W32.of_int (-3759364));
(W32.of_int (-1197226)); (W32.of_int (-3193378)); (W32.of_int 900702);
(W32.of_int 1859098); (W32.of_int 909542); (W32.of_int 819034);
(W32.of_int 495491); (W32.of_int (-1613174)); (W32.of_int (-43260));
(W32.of_int (-522500)); (W32.of_int (-655327)); (W32.of_int (-3122442));
(W32.of_int 2031748); (W32.of_int 3207046); (W32.of_int (-3556995));
(W32.of_int (-525098)); (W32.of_int (-768622)); (W32.of_int (-3595838));
(W32.of_int 342297); (W32.of_int 286988); (W32.of_int (-2437823));
(W32.of_int 4108315); (W32.of_int 3437287); (W32.of_int (-3342277));
(W32.of_int 1735879); (W32.of_int 203044); (W32.of_int 2842341);
(W32.of_int 2691481); (W32.of_int (-2590150)); (W32.of_int 1265009);
(W32.of_int 4055324); (W32.of_int 1247620); (W32.of_int 2486353);
(W32.of_int 1595974); (W32.of_int (-3767016)); (W32.of_int 1250494);
(W32.of_int 2635921); (W32.of_int (-3548272)); (W32.of_int (-2994039));
(W32.of_int 1869119); (W32.of_int 1903435); (W32.of_int (-1050970));
(W32.of_int (-1333058)); (W32.of_int 1237275); (W32.of_int (-3318210));
(W32.of_int (-1430225)); (W32.of_int (-451100)); (W32.of_int 1312455);
(W32.of_int 3306115); (W32.of_int (-1962642)); (W32.of_int (-1279661));
(W32.of_int 1917081); (W32.of_int (-2546312)); (W32.of_int (-1374803));
(W32.of_int 1500165); (W32.of_int 777191); (W32.of_int 2235880);
(W32.of_int 3406031); (W32.of_int (-542412)); (W32.of_int (-2831860));
(W32.of_int (-1671176)); (W32.of_int (-1846953)); (W32.of_int (-2584293));
(W32.of_int (-3724270)); (W32.of_int 594136); (W32.of_int (-3776993));
(W32.of_int (-2013608)); (W32.of_int 2432395); (W32.of_int 2454455);
(W32.of_int (-164721)); (W32.of_int 1957272); (W32.of_int 3369112);
(W32.of_int 185531); (W32.of_int (-1207385)); (W32.of_int (-3183426));
(W32.of_int 162844); (W32.of_int 1616392); (W32.of_int 3014001);
(W32.of_int 810149); (W32.of_int 1652634); (W32.of_int (-3694233));
(W32.of_int (-1799107)); (W32.of_int (-3038916)); (W32.of_int 3523897);
(W32.of_int 3866901); (W32.of_int 269760); (W32.of_int 2213111);
(W32.of_int (-975884)); (W32.of_int 1717735); (W32.of_int 472078);
(W32.of_int (-426683)); (W32.of_int 1723600); (W32.of_int (-1803090));
(W32.of_int 1910376); (W32.of_int (-1667432)); (W32.of_int (-1104333));
(W32.of_int (-260646)); (W32.of_int (-3833893)); (W32.of_int (-2939036));
(W32.of_int (-2235985)); (W32.of_int (-420899)); (W32.of_int (-2286327));
(W32.of_int 183443); (W32.of_int (-976891)); (W32.of_int 1612842);
(W32.of_int (-3545687)); (W32.of_int (-554416)); (W32.of_int 3919660);
(W32.of_int (-48306)); (W32.of_int (-1362209)); (W32.of_int 3937738);
(W32.of_int 1400424); (W32.of_int (-846154)); (W32.of_int 1976782);
(W32.of_int 0)]).

module M = {
  proc __montgomery_reduce (a:W64.t) : W32.t = {
    var t:W32.t;
    var a32:W32.t;
    var v64:W64.t;
    a32 <- (truncateu32 a);
    v64 <- (sigextu64 a32);
    v64 <- (v64 * (W64.of_int 58728449));
    t <- (truncateu32 v64);
    v64 <- (sigextu64 t);
    v64 <- (v64 * (W64.of_int (- 8380417)));
    v64 <- (v64 + a);
    v64 <- (v64 `>>` (W8.of_int 32));
    t <- (truncateu32 v64);
    return t;
  }
  proc polynomial____invert_ntt_at_layer (polynomial:BArray1024.t,
                                          zeta_i:W64.t, lAYER:int) : 
  BArray1024.t * W64.t = {
    var sTEP:int;
    var rOUNDS:int;
    var zetas:BArray1024.t;
    var round:W64.t;
    var offset:W64.t;
    var bound:W64.t;
    var t:W32.t;
    var left_0:W32.t;
    var right_0:W32.t;
    var zeta_0:W64.t;
    var t64:W64.t;
    zetas <- witness;
    sTEP <- (1 `<<` lAYER);
    rOUNDS <- (128 `|>>` lAYER);
    zetas <- zETAS_TIMES_MONTGOMERY_R;
    round <- (W64.of_int 0);
    while ((round \ult (W64.of_int rOUNDS))) {
      zeta_i <- (zeta_i - (W64.of_int 1));
      offset <- round;
      offset <- (offset * (W64.of_int sTEP));
      offset <- (offset * (W64.of_int 2));
      bound <- offset;
      bound <- (bound + (W64.of_int sTEP));
      while ((offset \ult bound)) {
        t <-
        (BArray1024.get32 polynomial
        (W64.to_uint (offset + (W64.of_int sTEP))));
        t <- (t - (BArray1024.get32 polynomial (W64.to_uint offset)));
        left_0 <- (BArray1024.get32 polynomial (W64.to_uint offset));
        right_0 <-
        (BArray1024.get32 polynomial
        (W64.to_uint (offset + (W64.of_int sTEP))));
        left_0 <- (left_0 + right_0);
        polynomial <-
        (BArray1024.set32 polynomial (W64.to_uint offset) left_0);
        zeta_0 <- (sigextu64 (BArray1024.get32 zetas (W64.to_uint zeta_i)));
        t64 <- (sigextu64 t);
        t64 <- (t64 * zeta_0);
        t <@ __montgomery_reduce (t64);
        polynomial <-
        (BArray1024.set32 polynomial
        (W64.to_uint (offset + (W64.of_int sTEP))) t);
        offset <- (offset + (W64.of_int 1));
      }
      round <- (round + (W64.of_int 1));
    }
    return (polynomial, zeta_i);
  }
  proc polynomial__invert_ntt_montgomery (polynomial:BArray1024.t) : 
  BArray1024.t = {
    var zeta_i:W64.t;
    var lAYER:int;
    var j:W64.t;
    var coefficient64:W64.t;
    var coefficient:W32.t;
    zeta_i <- (W64.of_int 255);
    lAYER <- 0;
    while ((lAYER < 8)) {
      (polynomial, zeta_i) <@ polynomial____invert_ntt_at_layer (polynomial,
      zeta_i, lAYER);
      lAYER <- (lAYER + 1);
    }
    j <- (W64.of_int 0);
    while ((j \ult (W64.of_int 256))) {
      coefficient64 <-
      (sigextu64 (BArray1024.get32 polynomial (W64.to_uint j)));
      coefficient64 <- (coefficient64 * (W64.of_int 41978));
      coefficient <@ __montgomery_reduce (coefficient64);
      polynomial <-
      (BArray1024.set32 polynomial (W64.to_uint j) coefficient);
      j <- (j + (W64.of_int 1));
    }
    return polynomial;
  }
  proc mldsa_ref_invntt (polynomial:BArray1024.t) : BArray1024.t = {
    
    polynomial <@ polynomial__invert_ntt_montgomery (polynomial);
    return polynomial;
  }
  proc mldsa_ref_montgomery_reduce (a:W64.t) : W32.t = {
    var result:W32.t;
    result <@ __montgomery_reduce (a);
    return result;
  }
}.
