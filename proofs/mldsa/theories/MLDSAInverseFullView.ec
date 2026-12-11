(* Exact arithmetic and calls; only the eight source iterations are expanded. *)
require import AllCore IntDiv List.
from Jasmin require import JModel_x86.
require import BArray1024 MLDSAInverseTarget.

module MLDSAInverseFullView = {
  proc normalize(rp:BArray1024.t) : BArray1024.t = {
    var j,coefficient64:W64.t;
    var coefficient:W32.t;
    j <- W64.of_int 0;
    while (j \ult W64.of_int 256) {
      coefficient64 <- sigextu64 (BArray1024.get32 rp (W64.to_uint j));
      coefficient64 <- coefficient64 * W64.of_int 41978;
      coefficient <@ MLDSAInverseTarget.M.__montgomery_reduce(coefficient64);
      rp <- BArray1024.set32 rp (W64.to_uint j) coefficient;
      j <- j+W64.of_int 1;
    }
    return rp;
  }

  proc full_trace(rp:BArray1024.t) : BArray1024.t list * BArray1024.t = {
    var a0,a1,a2,a3,a4,a5,a6,a7,a8:BArray1024.t;
    var counter:W64.t;
    a0 <- rp;
    counter <- W64.of_int 255;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,0);
    a1 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,1);
    a2 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,2);
    a3 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,3);
    a4 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,4);
    a5 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,5);
    a6 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,6);
    a7 <- rp;
    (rp,counter) <@ MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer(rp,counter,7);
    a8 <- rp;
    rp <@ normalize(rp);
    return ([a0;a1;a2;a3;a4;a5;a6;a7;a8],rp);
  }

  proc full(rp:BArray1024.t) : BArray1024.t = {
    var trace:BArray1024.t list;
    (trace,rp) <@ full_trace(rp);
    return rp;
  }
}.
