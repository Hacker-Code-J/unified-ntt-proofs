(* Generated verification snapshots; not a native entry point. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JModel_x86.
require import BArray1024 HAETAELayerView.

(* Standard reversal of the eight low binary digits, written arithmetically. *)
op reverse8 (i:int) : int =
  (i %% 2)*128 + ((i %/ 2) %% 2)*64 + ((i %/ 4) %% 2)*32 +
  ((i %/ 8) %% 2)*16 + ((i %/ 16) %% 2)*8 +
  ((i %/ 32) %% 2)*4 + ((i %/ 64) %% 2)*2 + ((i %/ 128) %% 2).
op root_spec (i:int) : int = 426^(reverse8 i) %% 64513.

module HAETAEFullView = {
  proc full_trace(rp:BArray1024.t) : BArray1024.t list * BArray1024.t * int * int = {
    var a0,a1,a2,a3,a4,a5,a6,a7:BArray1024.t;
    var counter,width:int;
    a0 <- rp;
    counter <- 0;
    width <- 128;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a1 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a2 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a3 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a4 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a5 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a6 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    a7 <- rp;
    (rp,counter,width) <@ HAETAELayerView.layer(rp,counter,width);
    return ([a0;a1;a2;a3;a4;a5;a6;a7;rp],rp,counter,width);
  }
  proc full(rp:BArray1024.t) : BArray1024.t = {
    var trace:BArray1024.t list;
    var counter,width:int;
    (trace,rp,counter,width) <@ full_trace(rp);
    return rp;
  }
}.
