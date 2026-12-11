(* Generated snapshots of actual scalar source calls. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget.

op reverse8 (i:int) : int =
  (i %% 2)*128 + ((i %/ 2) %% 2)*64 + ((i %/ 4) %% 2)*32 +
  ((i %/ 8) %% 2)*16 + ((i %/ 16) %% 2)*8 +
  ((i %/ 32) %% 2)*4 + ((i %/ 64) %% 2)*2 + ((i %/ 128) %% 2).
op root_spec (i:int) : int = 1753^(reverse8 i) %% 8380417.

module MLDSAFullView = {
  proc full_trace(rp:BArray1024.t) : BArray1024.t list * BArray1024.t * W64.t = {
    var a0,a1,a2,a3,a4,a5,a6,a7:BArray1024.t;
    var counter:W64.t;
    a0 <- rp;
    counter <- W64.of_int (-1);
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,7);
    a1 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,6);
    a2 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,5);
    a3 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,4);
    a4 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,3);
    a5 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,2);
    a6 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,1);
    a7 <- rp;
    (rp,counter) <@ MLDSARefTarget.M.polynomial____ntt_at_layer(rp,counter,0);
    return ([a0;a1;a2;a3;a4;a5;a6;a7;rp],rp,counter);
  }
  proc full(rp:BArray1024.t) : BArray1024.t = {
    var trace:BArray1024.t list;
    var counter:W64.t;
    (trace,rp,counter) <@ full_trace(rp);
    return rp;
  }
}.
