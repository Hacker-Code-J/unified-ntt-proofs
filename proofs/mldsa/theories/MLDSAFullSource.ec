(* Unroll the actual eight layer calls; arithmetic is deliberately abstract here. *)
require import AllCore IntDiv List.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSARefTarget MLDSAFullView.

lemma actual_ntt_full_equiv :
  equiv [MLDSARefTarget.M.polynomial__ntt ~ MLDSAFullView.full :
    polynomial{1}=rp{2} ==> ={res}].
proof.
proc.
inline {2} MLDSAFullView.full_trace.
seq 3 3 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=7).
+ by auto.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=6).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=5).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=4).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=3).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=2).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=1).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1}=0).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 1 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter0{2} /\
  inc{1} = -1 /\ lAYER{1} = -1).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
rcondf {1} 1; first by auto => /#.
by auto.
qed.

lemma export_internal_equiv :
  equiv [MLDSARefTarget.M.mldsa_ref_ntt ~ MLDSARefTarget.M.polynomial__ntt :
    ={polynomial} ==> ={res}].
proof.
proc.
inline {1} MLDSARefTarget.M.polynomial__ntt.
by sim.
qed.

lemma actual_export_full_equiv :
  equiv [MLDSARefTarget.M.mldsa_ref_ntt ~ MLDSAFullView.full :
    polynomial{1}=rp{2} ==> ={res}].
proof.
transitivity MLDSARefTarget.M.polynomial__ntt
  (={polynomial} ==> ={res})
  (polynomial{1}=rp{2} ==> ={res}).
+ move=> &1 &2 H; exists polynomial{1}; smt().
+ by move=> &1 &2 &3 />.
+ exact export_internal_equiv.
exact actual_ntt_full_equiv.
qed.
