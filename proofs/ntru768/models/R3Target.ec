require import AllCore IntDiv CoreMap List Distr.

from Jasmin require import JModel_x86.

import SLH64.

require import BArray8 BArray192 BArray1536 SBArray192_192.

abbrev bm__NTRUPLUS_ZETAS96 =
(BArray192.of_list16
[(W16.of_int 223); (W16.of_int 1138); (W16.of_int (-1059));
(W16.of_int (-397)); (W16.of_int (-183)); (W16.of_int 1655);
(W16.of_int 559); (W16.of_int (-1674)); (W16.of_int 277); (W16.of_int 933);
(W16.of_int 1723); (W16.of_int 437); (W16.of_int (-1514)); (W16.of_int 242);
(W16.of_int 1640); (W16.of_int 432); (W16.of_int (-1583)); (W16.of_int 696);
(W16.of_int 774); (W16.of_int 1671); (W16.of_int 927); (W16.of_int 514);
(W16.of_int 512); (W16.of_int 489); (W16.of_int 297); (W16.of_int 601);
(W16.of_int 1473); (W16.of_int 1130); (W16.of_int 1322); (W16.of_int 871);
(W16.of_int 760); (W16.of_int 1212); (W16.of_int (-312));
(W16.of_int (-352)); (W16.of_int 443); (W16.of_int 943); (W16.of_int 8);
(W16.of_int 1250); (W16.of_int (-100)); (W16.of_int 1660);
(W16.of_int (-31)); (W16.of_int 1206); (W16.of_int (-1341));
(W16.of_int (-1247)); (W16.of_int 444); (W16.of_int 235); (W16.of_int 1364);
(W16.of_int (-1209)); (W16.of_int 361); (W16.of_int 230); (W16.of_int 673);
(W16.of_int 582); (W16.of_int 1409); (W16.of_int 1501); (W16.of_int 1401);
(W16.of_int 251); (W16.of_int 1022); (W16.of_int (-1063)); (W16.of_int 1053);
(W16.of_int 1188); (W16.of_int 417); (W16.of_int (-1391));
(W16.of_int (-27)); (W16.of_int (-1626)); (W16.of_int 1685);
(W16.of_int (-315)); (W16.of_int 1408); (W16.of_int (-1248));
(W16.of_int 400); (W16.of_int 274); (W16.of_int (-1543)); (W16.of_int 32);
(W16.of_int (-1550)); (W16.of_int 1531); (W16.of_int (-1367));
(W16.of_int (-124)); (W16.of_int 1458); (W16.of_int 1379);
(W16.of_int (-940)); (W16.of_int (-1681)); (W16.of_int 22);
(W16.of_int 1709); (W16.of_int (-275)); (W16.of_int 1108); (W16.of_int 354);
(W16.of_int (-1728)); (W16.of_int (-968)); (W16.of_int 858);
(W16.of_int 1221); (W16.of_int (-218)); (W16.of_int 294);
(W16.of_int (-732)); (W16.of_int (-1095)); (W16.of_int 892);
(W16.of_int 1588); (W16.of_int (-779))]).

module M = {
  proc fwd__Stage1____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Stage1____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Stage1__jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 (rp:BArray1536.t,
                                                                    ap:BArray1536.t) : 
  BArray1536.t = {
    var i:W64.t;
    var a0:W16.t;
    var a1:W16.t;
    var acc:W32.t;
    var t:W16.t;
    var lo:W16.t;
    var hi:W16.t;
    var  _0:W64.t;
     _0 <- (init_msf);
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int (768 %/ 2)))) {
      a0 <- (BArray1536.get16 ap (W64.to_uint i));
      a1 <-
      (BArray1536.get16 ap (W64.to_uint (i + (W64.of_int (768 %/ 2)))));
      acc <@ fwd__Stage1____mul_i16 ((W16.of_int (- 1033)), a1);
      t <@ fwd__Stage1____montgomery_reduce (acc);
      lo <- a0;
      lo <- (lo + t);
      hi <- a0;
      hi <- (hi + a1);
      hi <- (hi - t);
      rp <- (BArray1536.set16 rp (W64.to_uint i) lo);
      rp <-
      (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int (768 %/ 2)))) hi);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix3____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Radix3____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Radix3__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 (rp:BArray1536.t) : 
  BArray1536.t = {
    var i:W64.t;
    var a0:W16.t;
    var a1:W16.t;
    var a2:W16.t;
    var acc:W32.t;
    var t1:W16.t;
    var t2:W16.t;
    var td:W16.t;
    var t3:W16.t;
    var r0:W16.t;
    var r1:W16.t;
    var r2:W16.t;
    var  _0:W64.t;
     _0 <- (init_msf);
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int 128))) {
      a0 <- (BArray1536.get16 rp (W64.to_uint i));
      a1 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 128))));
      a2 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 256))));
      acc <@ fwd__Radix3____mul_i16 ((W16.of_int (- 682)), a1);
      t1 <@ fwd__Radix3____montgomery_reduce (acc);
      acc <@ fwd__Radix3____mul_i16 ((W16.of_int (- 248)), a2);
      t2 <@ fwd__Radix3____montgomery_reduce (acc);
      td <- t1;
      td <- (td - t2);
      acc <@ fwd__Radix3____mul_i16 ((W16.of_int (- 886)), td);
      t3 <@ fwd__Radix3____montgomery_reduce (acc);
      r0 <- a0;
      r0 <- (r0 + t1);
      r0 <- (r0 + t2);
      r1 <- a0;
      r1 <- (r1 - t2);
      r1 <- (r1 + t3);
      r2 <- a0;
      r2 <- (r2 - t1);
      r2 <- (r2 - t3);
      rp <- (BArray1536.set16 rp (W64.to_uint i) r0);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 128))) r1);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 256))) r2);
      i <- (i + (W64.of_int 1));
    }
    i <- (W64.of_int 384);
    while ((i \ult (W64.of_int 512))) {
      a0 <- (BArray1536.get16 rp (W64.to_uint i));
      a1 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 128))));
      a2 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 256))));
      acc <@ fwd__Radix3____mul_i16 ((W16.of_int (- 708)), a1);
      t1 <@ fwd__Radix3____montgomery_reduce (acc);
      acc <@ fwd__Radix3____mul_i16 ((W16.of_int 682), a2);
      t2 <@ fwd__Radix3____montgomery_reduce (acc);
      td <- t1;
      td <- (td - t2);
      acc <@ fwd__Radix3____mul_i16 ((W16.of_int (- 886)), td);
      t3 <@ fwd__Radix3____montgomery_reduce (acc);
      r0 <- a0;
      r0 <- (r0 + t1);
      r0 <- (r0 + t2);
      r1 <- a0;
      r1 <- (r1 - t2);
      r1 <- (r1 + t3);
      r2 <- a0;
      r2 <- (r2 - t1);
      r2 <- (r2 - t3);
      rp <- (BArray1536.set16 rp (W64.to_uint i) r0);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 128))) r1);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 256))) r2);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix2_64____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Radix2_64____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Radix2_64____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc fwd__Radix2_64____radix2_64_block (rp:BArray1536.t, base:W64.t,
                                          zeta_0:W16.t) : BArray1536.t = {
    var aux:W16.t;
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var acc:W32.t;
    var t:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var diff:W16.t;
    var sum:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 64));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 64))));
      acc <@ fwd__Radix2_64____mul_i16 (zeta_0, high);
      t <@ fwd__Radix2_64____montgomery_reduce (acc);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      aux <@ fwd__Radix2_64____barrett_reduce (diff);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 64))) aux);
      aux <@ fwd__Radix2_64____barrett_reduce (sum);
      rp <- (BArray1536.set16 rp (W64.to_uint i) aux);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ fwd__Radix2_64____radix2_64_block (rp, (W64.of_int 0),
    (W16.of_int 1));
    rp <@ fwd__Radix2_64____radix2_64_block (rp, (W64.of_int 128),
    (W16.of_int (- 722)));
    rp <@ fwd__Radix2_64____radix2_64_block (rp, (W64.of_int 256),
    (W16.of_int (- 723)));
    rp <@ fwd__Radix2_64____radix2_64_block (rp, (W64.of_int 384),
    (W16.of_int (- 257)));
    rp <@ fwd__Radix2_64____radix2_64_block (rp, (W64.of_int 512),
    (W16.of_int (- 1124)));
    rp <@ fwd__Radix2_64____radix2_64_block (rp, (W64.of_int 640),
    (W16.of_int (- 867)));
    return rp;
  }
  proc fwd__Radix2_32____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Radix2_32____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Radix2_32____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc fwd__Radix2_32____radix2_32_block (rp:BArray1536.t, base:W64.t,
                                          zeta_0:W16.t) : BArray1536.t = {
    var aux:W16.t;
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var acc:W32.t;
    var t:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var diff:W16.t;
    var sum:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 32));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 32))));
      acc <@ fwd__Radix2_32____mul_i16 (zeta_0, high);
      t <@ fwd__Radix2_32____montgomery_reduce (acc);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      aux <@ fwd__Radix2_32____barrett_reduce (diff);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 32))) aux);
      aux <@ fwd__Radix2_32____barrett_reduce (sum);
      rp <- (BArray1536.set16 rp (W64.to_uint i) aux);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 0),
    (W16.of_int (- 256)));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 64),
    (W16.of_int 1484));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 128),
    (W16.of_int 1262));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 192),
    (W16.of_int (- 1590)));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 256),
    (W16.of_int 1611));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 320),
    (W16.of_int 222));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 384),
    (W16.of_int 1164));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 448),
    (W16.of_int (- 1346)));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 512),
    (W16.of_int 1716));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 576),
    (W16.of_int (- 1521)));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 640),
    (W16.of_int (- 357)));
    rp <@ fwd__Radix2_32____radix2_32_block (rp, (W64.of_int 704),
    (W16.of_int 395));
    return rp;
  }
  proc fwd__Radix2_16____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Radix2_16____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Radix2_16____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc fwd__Radix2_16____radix2_16_block (rp:BArray1536.t, base:W64.t,
                                          zeta_0:W16.t) : BArray1536.t = {
    var aux:W16.t;
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var acc:W32.t;
    var t:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var diff:W16.t;
    var sum:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 16));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 16))));
      acc <@ fwd__Radix2_16____mul_i16 (zeta_0, high);
      t <@ fwd__Radix2_16____montgomery_reduce (acc);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      aux <@ fwd__Radix2_16____barrett_reduce (diff);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 16))) aux);
      aux <@ fwd__Radix2_16____barrett_reduce (sum);
      rp <- (BArray1536.set16 rp (W64.to_uint i) aux);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 0),
    (W16.of_int (- 455)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 32),
    (W16.of_int 639));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 64),
    (W16.of_int 502));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 96),
    (W16.of_int 655));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 128),
    (W16.of_int (- 699)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 160),
    (W16.of_int 541));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 192),
    (W16.of_int 95));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 224),
    (W16.of_int (- 1577)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 256),
    (W16.of_int (- 1241)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 288),
    (W16.of_int 550));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 320),
    (W16.of_int (- 44)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 352),
    (W16.of_int 39));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 384),
    (W16.of_int (- 820)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 416),
    (W16.of_int (- 216)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 448),
    (W16.of_int (- 121)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 480),
    (W16.of_int (- 757)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 512),
    (W16.of_int (- 348)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 544),
    (W16.of_int 937));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 576),
    (W16.of_int 893));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 608),
    (W16.of_int 387));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 640),
    (W16.of_int (- 603)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 672),
    (W16.of_int 1713));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 704),
    (W16.of_int (- 1105)));
    rp <@ fwd__Radix2_16____radix2_16_block (rp, (W64.of_int 736),
    (W16.of_int 1058));
    return rp;
  }
  proc fwd__Radix2_8____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Radix2_8____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Radix2_8____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc fwd__Radix2_8____radix2_8_block (rp:BArray1536.t, base:W64.t,
                                        zeta_0:W16.t) : BArray1536.t = {
    var aux:W16.t;
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var acc:W32.t;
    var t:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var diff:W16.t;
    var sum:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 8));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 8))));
      acc <@ fwd__Radix2_8____mul_i16 (zeta_0, high);
      t <@ fwd__Radix2_8____montgomery_reduce (acc);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      aux <@ fwd__Radix2_8____barrett_reduce (diff);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 8))) aux);
      aux <@ fwd__Radix2_8____barrett_reduce (sum);
      rp <- (BArray1536.set16 rp (W64.to_uint i) aux);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 0),
    (W16.of_int 1449));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 16),
    (W16.of_int 837));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 32),
    (W16.of_int 901));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 48),
    (W16.of_int 1637));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 64),
    (W16.of_int (- 569)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 80),
    (W16.of_int (- 1617)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 96),
    (W16.of_int (- 1530)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 112),
    (W16.of_int 1199));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 128),
    (W16.of_int 50));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 144),
    (W16.of_int (- 830)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 160),
    (W16.of_int (- 625)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 176),
    (W16.of_int 4));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 192),
    (W16.of_int 176));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 208),
    (W16.of_int (- 156)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 224),
    (W16.of_int 1257));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 240),
    (W16.of_int (- 1507)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 256),
    (W16.of_int (- 380)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 272),
    (W16.of_int (- 606)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 288),
    (W16.of_int 1293));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 304),
    (W16.of_int 661));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 320),
    (W16.of_int 1428));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 336),
    (W16.of_int (- 1580)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 352),
    (W16.of_int (- 565)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 368),
    (W16.of_int (- 992)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 384),
    (W16.of_int 548));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 400),
    (W16.of_int (- 800)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 416),
    (W16.of_int 64));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 432),
    (W16.of_int (- 371)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 448),
    (W16.of_int 961));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 464),
    (W16.of_int 641));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 480),
    (W16.of_int 87));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 496),
    (W16.of_int 630));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 512),
    (W16.of_int 675));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 528),
    (W16.of_int (- 834)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 544),
    (W16.of_int 205));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 560),
    (W16.of_int 54));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 576),
    (W16.of_int (- 1081)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 592),
    (W16.of_int 1351));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 608),
    (W16.of_int 1413));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 624),
    (W16.of_int (- 1331)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 640),
    (W16.of_int (- 1673)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 656),
    (W16.of_int (- 1267)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 672),
    (W16.of_int (- 1558)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 688),
    (W16.of_int 281));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 704),
    (W16.of_int (- 1464)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 720),
    (W16.of_int (- 588)));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 736),
    (W16.of_int 1015));
    rp <@ fwd__Radix2_8____radix2_8_block (rp, (W64.of_int 752),
    (W16.of_int 436));
    return rp;
  }
  proc fwd__Radix2_4____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc fwd__Radix2_4____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc fwd__Radix2_4____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc fwd__Radix2_4____radix2_4_block (rp:BArray1536.t, base:W64.t,
                                        zeta_0:W16.t) : BArray1536.t = {
    var aux:W16.t;
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var acc:W32.t;
    var t:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var diff:W16.t;
    var sum:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 4));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 4))));
      acc <@ fwd__Radix2_4____mul_i16 (zeta_0, high);
      t <@ fwd__Radix2_4____montgomery_reduce (acc);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      wd <- (sigextu32 low);
      td <- (sigextu32 t);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      aux <@ fwd__Radix2_4____barrett_reduce (diff);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 4))) aux);
      aux <@ fwd__Radix2_4____barrett_reduce (sum);
      rp <- (BArray1536.set16 rp (W64.to_uint i) aux);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc fwd__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 0),
    (W16.of_int 223));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 8),
    (W16.of_int 1138));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 16),
    (W16.of_int (- 1059)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 24),
    (W16.of_int (- 397)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 32),
    (W16.of_int (- 183)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 40),
    (W16.of_int 1655));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 48),
    (W16.of_int 559));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 56),
    (W16.of_int (- 1674)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 64),
    (W16.of_int 277));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 72),
    (W16.of_int 933));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 80),
    (W16.of_int 1723));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 88),
    (W16.of_int 437));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 96),
    (W16.of_int (- 1514)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 104),
    (W16.of_int 242));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 112),
    (W16.of_int 1640));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 120),
    (W16.of_int 432));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 128),
    (W16.of_int (- 1583)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 136),
    (W16.of_int 696));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 144),
    (W16.of_int 774));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 152),
    (W16.of_int 1671));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 160),
    (W16.of_int 927));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 168),
    (W16.of_int 514));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 176),
    (W16.of_int 512));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 184),
    (W16.of_int 489));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 192),
    (W16.of_int 297));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 200),
    (W16.of_int 601));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 208),
    (W16.of_int 1473));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 216),
    (W16.of_int 1130));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 224),
    (W16.of_int 1322));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 232),
    (W16.of_int 871));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 240),
    (W16.of_int 760));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 248),
    (W16.of_int 1212));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 256),
    (W16.of_int (- 312)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 264),
    (W16.of_int (- 352)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 272),
    (W16.of_int 443));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 280),
    (W16.of_int 943));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 288),
    (W16.of_int 8));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 296),
    (W16.of_int 1250));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 304),
    (W16.of_int (- 100)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 312),
    (W16.of_int 1660));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 320),
    (W16.of_int (- 31)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 328),
    (W16.of_int 1206));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 336),
    (W16.of_int (- 1341)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 344),
    (W16.of_int (- 1247)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 352),
    (W16.of_int 444));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 360),
    (W16.of_int 235));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 368),
    (W16.of_int 1364));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 376),
    (W16.of_int (- 1209)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 384),
    (W16.of_int 361));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 392),
    (W16.of_int 230));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 400),
    (W16.of_int 673));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 408),
    (W16.of_int 582));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 416),
    (W16.of_int 1409));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 424),
    (W16.of_int 1501));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 432),
    (W16.of_int 1401));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 440),
    (W16.of_int 251));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 448),
    (W16.of_int 1022));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 456),
    (W16.of_int (- 1063)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 464),
    (W16.of_int 1053));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 472),
    (W16.of_int 1188));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 480),
    (W16.of_int 417));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 488),
    (W16.of_int (- 1391)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 496),
    (W16.of_int (- 27)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 504),
    (W16.of_int (- 1626)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 512),
    (W16.of_int 1685));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 520),
    (W16.of_int (- 315)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 528),
    (W16.of_int 1408));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 536),
    (W16.of_int (- 1248)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 544),
    (W16.of_int 400));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 552),
    (W16.of_int 274));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 560),
    (W16.of_int (- 1543)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 568),
    (W16.of_int 32));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 576),
    (W16.of_int (- 1550)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 584),
    (W16.of_int 1531));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 592),
    (W16.of_int (- 1367)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 600),
    (W16.of_int (- 124)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 608),
    (W16.of_int 1458));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 616),
    (W16.of_int 1379));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 624),
    (W16.of_int (- 940)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 632),
    (W16.of_int (- 1681)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 640),
    (W16.of_int 22));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 648),
    (W16.of_int 1709));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 656),
    (W16.of_int (- 275)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 664),
    (W16.of_int 1108));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 672),
    (W16.of_int 354));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 680),
    (W16.of_int (- 1728)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 688),
    (W16.of_int (- 968)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 696),
    (W16.of_int 858));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 704),
    (W16.of_int 1221));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 712),
    (W16.of_int (- 218)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 720),
    (W16.of_int 294));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 728),
    (W16.of_int (- 732)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 736),
    (W16.of_int (- 1095)));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 744),
    (W16.of_int 892));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 752),
    (W16.of_int 1588));
    rp <@ fwd__Radix2_4____radix2_4_block (rp, (W64.of_int 760),
    (W16.of_int (- 779)));
    return rp;
  }
  proc fwd__jade_ntruplus_ntruplus768_amd64_ref_ntt (rp:BArray1536.t,
                                                     ap:BArray1536.t) : 
  BArray1536.t = {
    
    rp <@ fwd__Stage1__jade_ntruplus_ntruplus768_amd64_ref_ntt_stage1 (
    rp, ap);
    rp <@ fwd__Radix3__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix3 (rp);
    rp <@ fwd__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_64 (
    rp);
    rp <@ fwd__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_32 (
    rp);
    rp <@ fwd__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_16 (
    rp);
    rp <@ fwd__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_8 (
    rp);
    rp <@ fwd__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_ntt_radix2_4 (
    rp);
    return rp;
  }
  proc inv__Radix2_4____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Radix2_4____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Radix2_4____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc inv__Radix2_4____invntt_radix2_4_block (rp:BArray1536.t, base:W64.t,
                                               zeta_0:W16.t) : BArray1536.t = {
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var sum:W16.t;
    var diff:W16.t;
    var acc:W32.t;
    var prod:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 4));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 4))));
      wd <- (sigextu32 low);
      td <- (sigextu32 high);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      wd <- (sigextu32 high);
      td <- (sigextu32 low);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      sum <@ inv__Radix2_4____barrett_reduce (sum);
      acc <@ inv__Radix2_4____mul_i16 (zeta_0, diff);
      prod <@ inv__Radix2_4____montgomery_reduce (acc);
      rp <- (BArray1536.set16 rp (W64.to_uint i) sum);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 4))) prod);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_4 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 0),
    (W16.of_int (- 779)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 8),
    (W16.of_int 1588));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 16),
    (W16.of_int 892));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 24),
    (W16.of_int (- 1095)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 32),
    (W16.of_int (- 732)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 40),
    (W16.of_int 294));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 48),
    (W16.of_int (- 218)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 56),
    (W16.of_int 1221));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 64),
    (W16.of_int 858));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 72),
    (W16.of_int (- 968)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 80),
    (W16.of_int (- 1728)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 88),
    (W16.of_int 354));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 96),
    (W16.of_int 1108));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 104),
    (W16.of_int (- 275)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 112),
    (W16.of_int 1709));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 120),
    (W16.of_int 22));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 128),
    (W16.of_int (- 1681)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 136),
    (W16.of_int (- 940)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 144),
    (W16.of_int 1379));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 152),
    (W16.of_int 1458));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 160),
    (W16.of_int (- 124)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 168),
    (W16.of_int (- 1367)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 176),
    (W16.of_int 1531));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 184),
    (W16.of_int (- 1550)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 192),
    (W16.of_int 32));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 200),
    (W16.of_int (- 1543)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 208),
    (W16.of_int 274));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 216),
    (W16.of_int 400));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 224),
    (W16.of_int (- 1248)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 232),
    (W16.of_int 1408));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 240),
    (W16.of_int (- 315)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 248),
    (W16.of_int 1685));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 256),
    (W16.of_int (- 1626)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 264),
    (W16.of_int (- 27)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 272),
    (W16.of_int (- 1391)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 280),
    (W16.of_int 417));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 288),
    (W16.of_int 1188));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 296),
    (W16.of_int 1053));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 304),
    (W16.of_int (- 1063)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 312),
    (W16.of_int 1022));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 320),
    (W16.of_int 251));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 328),
    (W16.of_int 1401));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 336),
    (W16.of_int 1501));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 344),
    (W16.of_int 1409));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 352),
    (W16.of_int 582));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 360),
    (W16.of_int 673));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 368),
    (W16.of_int 230));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 376),
    (W16.of_int 361));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 384),
    (W16.of_int (- 1209)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 392),
    (W16.of_int 1364));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 400),
    (W16.of_int 235));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 408),
    (W16.of_int 444));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 416),
    (W16.of_int (- 1247)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 424),
    (W16.of_int (- 1341)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 432),
    (W16.of_int 1206));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 440),
    (W16.of_int (- 31)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 448),
    (W16.of_int 1660));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 456),
    (W16.of_int (- 100)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 464),
    (W16.of_int 1250));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 472),
    (W16.of_int 8));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 480),
    (W16.of_int 943));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 488),
    (W16.of_int 443));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 496),
    (W16.of_int (- 352)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 504),
    (W16.of_int (- 312)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 512),
    (W16.of_int 1212));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 520),
    (W16.of_int 760));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 528),
    (W16.of_int 871));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 536),
    (W16.of_int 1322));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 544),
    (W16.of_int 1130));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 552),
    (W16.of_int 1473));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 560),
    (W16.of_int 601));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 568),
    (W16.of_int 297));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 576),
    (W16.of_int 489));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 584),
    (W16.of_int 512));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 592),
    (W16.of_int 514));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 600),
    (W16.of_int 927));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 608),
    (W16.of_int 1671));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 616),
    (W16.of_int 774));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 624),
    (W16.of_int 696));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 632),
    (W16.of_int (- 1583)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 640),
    (W16.of_int 432));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 648),
    (W16.of_int 1640));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 656),
    (W16.of_int 242));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 664),
    (W16.of_int (- 1514)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 672),
    (W16.of_int 437));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 680),
    (W16.of_int 1723));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 688),
    (W16.of_int 933));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 696),
    (W16.of_int 277));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 704),
    (W16.of_int (- 1674)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 712),
    (W16.of_int 559));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 720),
    (W16.of_int 1655));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 728),
    (W16.of_int (- 183)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 736),
    (W16.of_int (- 397)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 744),
    (W16.of_int (- 1059)));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 752),
    (W16.of_int 1138));
    rp <@ inv__Radix2_4____invntt_radix2_4_block (rp, (W64.of_int 760),
    (W16.of_int 223));
    return rp;
  }
  proc inv__Radix2_8____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Radix2_8____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Radix2_8____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc inv__Radix2_8____invntt_radix2_8_block (rp:BArray1536.t, base:W64.t,
                                               zeta_0:W16.t) : BArray1536.t = {
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var sum:W16.t;
    var diff:W16.t;
    var acc:W32.t;
    var prod:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 8));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 8))));
      wd <- (sigextu32 low);
      td <- (sigextu32 high);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      wd <- (sigextu32 high);
      td <- (sigextu32 low);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      sum <@ inv__Radix2_8____barrett_reduce (sum);
      acc <@ inv__Radix2_8____mul_i16 (zeta_0, diff);
      prod <@ inv__Radix2_8____montgomery_reduce (acc);
      rp <- (BArray1536.set16 rp (W64.to_uint i) sum);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 8))) prod);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_8 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 0),
    (W16.of_int 436));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 16),
    (W16.of_int 1015));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 32),
    (W16.of_int (- 588)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 48),
    (W16.of_int (- 1464)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 64),
    (W16.of_int 281));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 80),
    (W16.of_int (- 1558)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 96),
    (W16.of_int (- 1267)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 112),
    (W16.of_int (- 1673)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 128),
    (W16.of_int (- 1331)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 144),
    (W16.of_int 1413));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 160),
    (W16.of_int 1351));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 176),
    (W16.of_int (- 1081)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 192),
    (W16.of_int 54));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 208),
    (W16.of_int 205));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 224),
    (W16.of_int (- 834)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 240),
    (W16.of_int 675));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 256),
    (W16.of_int 630));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 272),
    (W16.of_int 87));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 288),
    (W16.of_int 641));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 304),
    (W16.of_int 961));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 320),
    (W16.of_int (- 371)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 336),
    (W16.of_int 64));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 352),
    (W16.of_int (- 800)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 368),
    (W16.of_int 548));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 384),
    (W16.of_int (- 992)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 400),
    (W16.of_int (- 565)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 416),
    (W16.of_int (- 1580)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 432),
    (W16.of_int 1428));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 448),
    (W16.of_int 661));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 464),
    (W16.of_int 1293));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 480),
    (W16.of_int (- 606)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 496),
    (W16.of_int (- 380)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 512),
    (W16.of_int (- 1507)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 528),
    (W16.of_int 1257));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 544),
    (W16.of_int (- 156)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 560),
    (W16.of_int 176));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 576),
    (W16.of_int 4));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 592),
    (W16.of_int (- 625)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 608),
    (W16.of_int (- 830)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 624),
    (W16.of_int 50));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 640),
    (W16.of_int 1199));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 656),
    (W16.of_int (- 1530)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 672),
    (W16.of_int (- 1617)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 688),
    (W16.of_int (- 569)));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 704),
    (W16.of_int 1637));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 720),
    (W16.of_int 901));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 736),
    (W16.of_int 837));
    rp <@ inv__Radix2_8____invntt_radix2_8_block (rp, (W64.of_int 752),
    (W16.of_int 1449));
    return rp;
  }
  proc inv__Radix2_16____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Radix2_16____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Radix2_16____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc inv__Radix2_16____invntt_radix2_16_block (rp:BArray1536.t, base:W64.t,
                                                 zeta_0:W16.t) : BArray1536.t = {
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var sum:W16.t;
    var diff:W16.t;
    var acc:W32.t;
    var prod:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 16));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 16))));
      wd <- (sigextu32 low);
      td <- (sigextu32 high);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      wd <- (sigextu32 high);
      td <- (sigextu32 low);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      sum <@ inv__Radix2_16____barrett_reduce (sum);
      acc <@ inv__Radix2_16____mul_i16 (zeta_0, diff);
      prod <@ inv__Radix2_16____montgomery_reduce (acc);
      rp <- (BArray1536.set16 rp (W64.to_uint i) sum);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 16))) prod);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_16 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 0),
    (W16.of_int 1058));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 32),
    (W16.of_int (- 1105)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 64),
    (W16.of_int 1713));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 96),
    (W16.of_int (- 603)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 128),
    (W16.of_int 387));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 160),
    (W16.of_int 893));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 192),
    (W16.of_int 937));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 224),
    (W16.of_int (- 348)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 256),
    (W16.of_int (- 757)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 288),
    (W16.of_int (- 121)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 320),
    (W16.of_int (- 216)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 352),
    (W16.of_int (- 820)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 384),
    (W16.of_int 39));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 416),
    (W16.of_int (- 44)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 448),
    (W16.of_int 550));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 480),
    (W16.of_int (- 1241)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 512),
    (W16.of_int (- 1577)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 544),
    (W16.of_int 95));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 576),
    (W16.of_int 541));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 608),
    (W16.of_int (- 699)));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 640),
    (W16.of_int 655));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 672),
    (W16.of_int 502));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 704),
    (W16.of_int 639));
    rp <@ inv__Radix2_16____invntt_radix2_16_block (rp, (W64.of_int 736),
    (W16.of_int (- 455)));
    return rp;
  }
  proc inv__Radix2_32____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Radix2_32____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Radix2_32____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc inv__Radix2_32____invntt_radix2_32_block (rp:BArray1536.t, base:W64.t,
                                                 zeta_0:W16.t) : BArray1536.t = {
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var sum:W16.t;
    var diff:W16.t;
    var acc:W32.t;
    var prod:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 32));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 32))));
      wd <- (sigextu32 low);
      td <- (sigextu32 high);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      wd <- (sigextu32 high);
      td <- (sigextu32 low);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      sum <@ inv__Radix2_32____barrett_reduce (sum);
      acc <@ inv__Radix2_32____mul_i16 (zeta_0, diff);
      prod <@ inv__Radix2_32____montgomery_reduce (acc);
      rp <- (BArray1536.set16 rp (W64.to_uint i) sum);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 32))) prod);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_32 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 0),
    (W16.of_int 395));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 64),
    (W16.of_int (- 357)));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 128),
    (W16.of_int (- 1521)));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 192),
    (W16.of_int 1716));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 256),
    (W16.of_int (- 1346)));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 320),
    (W16.of_int 1164));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 384),
    (W16.of_int 222));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 448),
    (W16.of_int 1611));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 512),
    (W16.of_int (- 1590)));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 576),
    (W16.of_int 1262));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 640),
    (W16.of_int 1484));
    rp <@ inv__Radix2_32____invntt_radix2_32_block (rp, (W64.of_int 704),
    (W16.of_int (- 256)));
    return rp;
  }
  proc inv__Radix2_64____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Radix2_64____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Radix2_64____barrett_reduce (a:W16.t) : W16.t = {
    var t:W16.t;
    var v:W32.t;
    var td:W32.t;
    var q:W32.t;
    v <- (W32.of_int 19412);
    td <- (sigextu32 a);
    td <- (td * v);
    td <- (td + (W32.of_int 33554432));
    td <- (td `|>>` (W8.of_int 26));
    t <- (truncateu16 td);
    q <- (W32.of_int 3457);
    td <- (sigextu32 t);
    td <- (td * q);
    t <- (truncateu16 td);
    t <- (a - t);
    return t;
  }
  proc inv__Radix2_64____invntt_radix2_64_block (rp:BArray1536.t, base:W64.t,
                                                 zeta_0:W16.t) : BArray1536.t = {
    var i:W64.t;
    var stop:W64.t;
    var low:W16.t;
    var high:W16.t;
    var wd:W32.t;
    var td:W32.t;
    var sum:W16.t;
    var diff:W16.t;
    var acc:W32.t;
    var prod:W16.t;
    i <- base;
    stop <- base;
    stop <- (stop + (W64.of_int 64));
    while ((i \ult stop)) {
      low <- (BArray1536.get16 rp (W64.to_uint i));
      high <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 64))));
      wd <- (sigextu32 low);
      td <- (sigextu32 high);
      wd <- (wd + td);
      sum <- (truncateu16 wd);
      wd <- (sigextu32 high);
      td <- (sigextu32 low);
      wd <- (wd - td);
      diff <- (truncateu16 wd);
      sum <@ inv__Radix2_64____barrett_reduce (sum);
      acc <@ inv__Radix2_64____mul_i16 (zeta_0, diff);
      prod <@ inv__Radix2_64____montgomery_reduce (acc);
      rp <- (BArray1536.set16 rp (W64.to_uint i) sum);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 64))) prod);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_64 (
  rp:BArray1536.t) : BArray1536.t = {
    var  _0:W64.t;
     _0 <- (init_msf);
    rp <@ inv__Radix2_64____invntt_radix2_64_block (rp, (W64.of_int 0),
    (W16.of_int (- 867)));
    rp <@ inv__Radix2_64____invntt_radix2_64_block (rp, (W64.of_int 128),
    (W16.of_int (- 1124)));
    rp <@ inv__Radix2_64____invntt_radix2_64_block (rp, (W64.of_int 256),
    (W16.of_int (- 257)));
    rp <@ inv__Radix2_64____invntt_radix2_64_block (rp, (W64.of_int 384),
    (W16.of_int (- 723)));
    rp <@ inv__Radix2_64____invntt_radix2_64_block (rp, (W64.of_int 512),
    (W16.of_int (- 722)));
    rp <@ inv__Radix2_64____invntt_radix2_64_block (rp, (W64.of_int 640),
    (W16.of_int 1));
    return rp;
  }
  proc inv__Radix3____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Radix3____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Radix3__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix3 (
  rp:BArray1536.t) : BArray1536.t = {
    var i:W64.t;
    var a0:W16.t;
    var a1:W16.t;
    var a2:W16.t;
    var td:W16.t;
    var acc:W32.t;
    var t1:W16.t;
    var t2:W16.t;
    var t3:W16.t;
    var r0:W16.t;
    var  _0:W64.t;
     _0 <- (init_msf);
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int 128))) {
      a0 <- (BArray1536.get16 rp (W64.to_uint i));
      a1 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 128))));
      a2 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 256))));
      td <- a1;
      td <- (td - a0);
      acc <@ inv__Radix3____mul_i16 ((W16.of_int (- 886)), td);
      t1 <@ inv__Radix3____montgomery_reduce (acc);
      td <- a2;
      td <- (td - a0);
      td <- (td + t1);
      acc <@ inv__Radix3____mul_i16 ((W16.of_int (- 708)), td);
      t2 <@ inv__Radix3____montgomery_reduce (acc);
      td <- a2;
      td <- (td - a1);
      td <- (td - t1);
      acc <@ inv__Radix3____mul_i16 ((W16.of_int 682), td);
      t3 <@ inv__Radix3____montgomery_reduce (acc);
      r0 <- a0;
      r0 <- (r0 + a1);
      r0 <- (r0 + a2);
      rp <- (BArray1536.set16 rp (W64.to_uint i) r0);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 128))) t2);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 256))) t3);
      i <- (i + (W64.of_int 1));
    }
    i <- (W64.of_int 384);
    while ((i \ult (W64.of_int 512))) {
      a0 <- (BArray1536.get16 rp (W64.to_uint i));
      a1 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 128))));
      a2 <- (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int 256))));
      td <- a1;
      td <- (td - a0);
      acc <@ inv__Radix3____mul_i16 ((W16.of_int (- 886)), td);
      t1 <@ inv__Radix3____montgomery_reduce (acc);
      td <- a2;
      td <- (td - a0);
      td <- (td + t1);
      acc <@ inv__Radix3____mul_i16 ((W16.of_int (- 682)), td);
      t2 <@ inv__Radix3____montgomery_reduce (acc);
      td <- a2;
      td <- (td - a1);
      td <- (td - t1);
      acc <@ inv__Radix3____mul_i16 ((W16.of_int (- 248)), td);
      t3 <@ inv__Radix3____montgomery_reduce (acc);
      r0 <- a0;
      r0 <- (r0 + a1);
      r0 <- (r0 + a2);
      rp <- (BArray1536.set16 rp (W64.to_uint i) r0);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 128))) t2);
      rp <- (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int 256))) t3);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__Final____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc inv__Final____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc inv__Final__jade_ntruplus_ntruplus768_amd64_ref_invntt_final (
  rp:BArray1536.t) : BArray1536.t = {
    var aux:W16.t;
    var i:W64.t;
    var lo:W16.t;
    var hi:W16.t;
    var t1:W16.t;
    var td:W16.t;
    var acc:W32.t;
    var t2:W16.t;
    var  _0:W64.t;
     _0 <- (init_msf);
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int (768 %/ 2)))) {
      lo <- (BArray1536.get16 rp (W64.to_uint i));
      hi <-
      (BArray1536.get16 rp (W64.to_uint (i + (W64.of_int (768 %/ 2)))));
      t1 <- lo;
      t1 <- (t1 + hi);
      td <- lo;
      td <- (td - hi);
      acc <@ inv__Final____mul_i16 ((W16.of_int (- 1665)), td);
      t2 <@ inv__Final____montgomery_reduce (acc);
      td <- t1;
      td <- (td - t2);
      acc <@ inv__Final____mul_i16 ((W16.of_int (- 811)), td);
      aux <@ inv__Final____montgomery_reduce (acc);
      rp <- (BArray1536.set16 rp (W64.to_uint i) aux);
      acc <@ inv__Final____mul_i16 ((W16.of_int (- 1622)), t2);
      aux <@ inv__Final____montgomery_reduce (acc);
      rp <-
      (BArray1536.set16 rp (W64.to_uint (i + (W64.of_int (768 %/ 2)))) aux);
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv____invntt_copy (rp:BArray1536.t, ap:BArray1536.t) : BArray1536.t = {
    var i:W64.t;
    var  _0:W64.t;
     _0 <- (init_msf);
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int 768))) {
      rp <-
      (BArray1536.set16 rp (W64.to_uint i)
      (BArray1536.get16 ap (W64.to_uint i)));
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc inv__jade_ntruplus_ntruplus768_amd64_ref_invntt (rp:BArray1536.t,
                                                        ap:BArray1536.t) : 
  BArray1536.t = {
    
    rp <@ inv____invntt_copy (rp, ap);
    rp <@ inv__Radix2_4__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_4 (
    rp);
    rp <@ inv__Radix2_8__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_8 (
    rp);
    rp <@ inv__Radix2_16__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_16 (
    rp);
    rp <@ inv__Radix2_32__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_32 (
    rp);
    rp <@ inv__Radix2_64__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix2_64 (
    rp);
    rp <@ inv__Radix3__jade_ntruplus_ntruplus768_amd64_ref_invntt_radix3 (
    rp);
    rp <@ inv__Final__jade_ntruplus_ntruplus768_amd64_ref_invntt_final (rp);
    return rp;
  }
  proc bm____mul_i16 (a:W16.t, b:W16.t) : W32.t = {
    var c:W32.t;
    var ad:W32.t;
    var bd:W32.t;
    ad <- (sigextu32 a);
    bd <- (sigextu32 b);
    c <- (ad * bd);
    return c;
  }
  proc bm____montgomery_reduce (a:W32.t) : W16.t = {
    var t:W16.t;
    var q:W32.t;
    var td:W32.t;
    var r:W32.t;
    q <- (W32.of_int 3457);
    td <- a;
    td <- (td * (W32.of_int 12929));
    t <- (truncateu16 td);
    td <- (sigextu32 t);
    r <- a;
    td <- (td * q);
    r <- (r - td);
    r <- (r `|>>` (W8.of_int 16));
    t <- (truncateu16 r);
    return t;
  }
  proc bm____basemul4 (r:BArray8.t, a:BArray8.t, b:BArray8.t, zeta_0:W16.t) : 
  BArray8.t = {
    var aux:W16.t;
    var acc:W32.t;
    var term:W32.t;
    acc <@ bm____mul_i16 ((BArray8.get16 a 1), (BArray8.get16 b 3));
    term <@ bm____mul_i16 ((BArray8.get16 a 2), (BArray8.get16 b 2));
    acc <- (acc + term);
    term <@ bm____mul_i16 ((BArray8.get16 a 3), (BArray8.get16 b 1));
    acc <- (acc + term);
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 0 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 a 2), (BArray8.get16 b 3));
    term <@ bm____mul_i16 ((BArray8.get16 a 3), (BArray8.get16 b 2));
    acc <- (acc + term);
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 1 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 a 3), (BArray8.get16 b 3));
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 2 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 0), zeta_0);
    term <@ bm____mul_i16 ((BArray8.get16 a 0), (BArray8.get16 b 0));
    acc <- (acc + term);
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 0 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 1), zeta_0);
    term <@ bm____mul_i16 ((BArray8.get16 a 0), (BArray8.get16 b 1));
    acc <- (acc + term);
    term <@ bm____mul_i16 ((BArray8.get16 a 1), (BArray8.get16 b 0));
    acc <- (acc + term);
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 1 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 2), zeta_0);
    term <@ bm____mul_i16 ((BArray8.get16 a 0), (BArray8.get16 b 2));
    acc <- (acc + term);
    term <@ bm____mul_i16 ((BArray8.get16 a 1), (BArray8.get16 b 1));
    acc <- (acc + term);
    term <@ bm____mul_i16 ((BArray8.get16 a 2), (BArray8.get16 b 0));
    acc <- (acc + term);
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 2 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 a 0), (BArray8.get16 b 3));
    term <@ bm____mul_i16 ((BArray8.get16 a 1), (BArray8.get16 b 2));
    acc <- (acc + term);
    term <@ bm____mul_i16 ((BArray8.get16 a 2), (BArray8.get16 b 1));
    acc <- (acc + term);
    term <@ bm____mul_i16 ((BArray8.get16 a 3), (BArray8.get16 b 0));
    acc <- (acc + term);
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 3 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 0), (W16.of_int 867));
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 0 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 1), (W16.of_int 867));
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 1 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 2), (W16.of_int 867));
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 2 aux);
    acc <@ bm____mul_i16 ((BArray8.get16 r 3), (W16.of_int 867));
    aux <@ bm____montgomery_reduce (acc);
    r <- (BArray8.set16 r 3 aux);
    return r;
  }
  proc bm__jade_ntruplus_ntruplus768_amd64_ref_poly_basemul (rp:BArray1536.t,
                                                             ap:BArray1536.t,
                                                             bp:BArray1536.t) : 
  BArray1536.t = {
    var zetasp:BArray192.t;
    var i:W64.t;
    var zeta_0:W16.t;
    var off:W64.t;
    var ta:BArray8.t;
    var tb:BArray8.t;
    var tr:BArray8.t;
    var  _0:W64.t;
    ta <- witness;
    tb <- witness;
    tr <- witness;
    zetasp <- witness;
     _0 <- (init_msf);
    zetasp <- (SBArray192_192.get_sub16 bm__NTRUPLUS_ZETAS96 0);
    i <- (W64.of_int 0);
    while ((i \ult (W64.of_int (768 %/ 8)))) {
      zeta_0 <- (BArray192.get16 zetasp (W64.to_uint i));
      off <- i;
      off <- (off `<<` (W8.of_int 3));
      ta <- (BArray8.set16 ta 0 (BArray1536.get16 ap (W64.to_uint off)));
      ta <-
      (BArray8.set16 ta 1
      (BArray1536.get16 ap (W64.to_uint (off + (W64.of_int 1)))));
      ta <-
      (BArray8.set16 ta 2
      (BArray1536.get16 ap (W64.to_uint (off + (W64.of_int 2)))));
      ta <-
      (BArray8.set16 ta 3
      (BArray1536.get16 ap (W64.to_uint (off + (W64.of_int 3)))));
      tb <- (BArray8.set16 tb 0 (BArray1536.get16 bp (W64.to_uint off)));
      tb <-
      (BArray8.set16 tb 1
      (BArray1536.get16 bp (W64.to_uint (off + (W64.of_int 1)))));
      tb <-
      (BArray8.set16 tb 2
      (BArray1536.get16 bp (W64.to_uint (off + (W64.of_int 2)))));
      tb <-
      (BArray8.set16 tb 3
      (BArray1536.get16 bp (W64.to_uint (off + (W64.of_int 3)))));
      tr <@ bm____basemul4 (tr, ta, tb, zeta_0);
      rp <- (BArray1536.set16 rp (W64.to_uint off) (BArray8.get16 tr 0));
      rp <-
      (BArray1536.set16 rp (W64.to_uint (off + (W64.of_int 1)))
      (BArray8.get16 tr 1));
      rp <-
      (BArray1536.set16 rp (W64.to_uint (off + (W64.of_int 2)))
      (BArray8.get16 tr 2));
      rp <-
      (BArray1536.set16 rp (W64.to_uint (off + (W64.of_int 3)))
      (BArray8.get16 tr 3));
      off <- (off + (W64.of_int 4));
      ta <- (BArray8.set16 ta 0 (BArray1536.get16 ap (W64.to_uint off)));
      ta <-
      (BArray8.set16 ta 1
      (BArray1536.get16 ap (W64.to_uint (off + (W64.of_int 1)))));
      ta <-
      (BArray8.set16 ta 2
      (BArray1536.get16 ap (W64.to_uint (off + (W64.of_int 2)))));
      ta <-
      (BArray8.set16 ta 3
      (BArray1536.get16 ap (W64.to_uint (off + (W64.of_int 3)))));
      tb <- (BArray8.set16 tb 0 (BArray1536.get16 bp (W64.to_uint off)));
      tb <-
      (BArray8.set16 tb 1
      (BArray1536.get16 bp (W64.to_uint (off + (W64.of_int 1)))));
      tb <-
      (BArray8.set16 tb 2
      (BArray1536.get16 bp (W64.to_uint (off + (W64.of_int 2)))));
      tb <-
      (BArray8.set16 tb 3
      (BArray1536.get16 bp (W64.to_uint (off + (W64.of_int 3)))));
      tr <@ bm____basemul4 (tr, ta, tb, (- zeta_0));
      rp <- (BArray1536.set16 rp (W64.to_uint off) (BArray8.get16 tr 0));
      rp <-
      (BArray1536.set16 rp (W64.to_uint (off + (W64.of_int 1)))
      (BArray8.get16 tr 1));
      rp <-
      (BArray1536.set16 rp (W64.to_uint (off + (W64.of_int 2)))
      (BArray8.get16 tr 2));
      rp <-
      (BArray1536.set16 rp (W64.to_uint (off + (W64.of_int 3)))
      (BArray8.get16 tr 3));
      i <- (i + (W64.of_int 1));
    }
    return rp;
  }
  proc r3_ntt (rp:BArray1536.t, ap:BArray1536.t) : BArray1536.t = {
    
    rp <@ fwd__jade_ntruplus_ntruplus768_amd64_ref_ntt (rp, ap);
    return rp;
  }
  proc r3_invntt (rp:BArray1536.t, ap:BArray1536.t) : BArray1536.t = {
    
    rp <@ inv__jade_ntruplus_ntruplus768_amd64_ref_invntt (rp, ap);
    return rp;
  }
  proc r3_basemul (rp:BArray1536.t, ap:BArray1536.t, bp:BArray1536.t) : 
  BArray1536.t = {
    
    rp <@ bm__jade_ntruplus_ntruplus768_amd64_ref_poly_basemul (rp, ap, bp);
    return rp;
  }
}.
