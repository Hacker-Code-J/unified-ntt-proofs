(* Generated verification snapshots; not a native entry point. *)
require import AllCore IntDiv List Ring.
from Jasmin require import JModel_x86.
require import BArray512 MLKEMLayerView MLKEMRefTarget.

(* Standard reversal of the seven low binary digits. *)
op reverse7 (i:int) : int =
  (i %% 2)*64 + ((i %/ 2) %% 2)*32 + ((i %/ 4) %% 2)*16 +
  ((i %/ 8) %% 2)*8 + ((i %/ 16) %% 2)*4 +
  ((i %/ 32) %% 2)*2 + ((i %/ 64) %% 2).
op root_spec (i:int) : int = 17^(reverse7 i) %% 3329.

module MLKEMFullView = {
  proc full_trace(rp:BArray512.t) : BArray512.t list * BArray512.t * int * int = {
    var a0,a1,a2,a3,a4,a5,a6,a7:BArray512.t;
    var counter,width:int;
    a0 <- rp;
    counter <- 0;
    width <- 128;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a1 <- rp;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a2 <- rp;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a3 <- rp;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a4 <- rp;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a5 <- rp;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a6 <- rp;
    (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    a7 <- rp;
    rp <@ MLKEMRefTarget.M.__poly_reduce(rp);
    return ([a0;a1;a2;a3;a4;a5;a6;a7;rp],rp,counter,width);
  }
  proc full(rp:BArray512.t) : BArray512.t = {
    var trace:BArray512.t list;
    var counter,width:int;
    (trace,rp,counter,width) <@ full_trace(rp);
    return rp;
  }
}.
