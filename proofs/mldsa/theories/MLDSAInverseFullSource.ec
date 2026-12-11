(* Expand only the eight native loop iterations; retain exact arithmetic. *)
require import AllCore IntDiv List.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseFullView MLDSAInverseFullSpec.
require MLDSAInverseFullComposition MLDSAInverseControl.

lemma actual_inverse_full_equiv :
  equiv [MLDSAInverseTarget.M.polynomial__invert_ntt_montgomery ~ MLDSAInverseFullView.full :
    polynomial{1}=rp{2} ==> ={res}].
proof.
proc.
inline {2} MLDSAInverseFullView.full_trace.
seq 2 3 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=0).
+ by auto.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=1).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=2).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=3).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=4).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=5).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=6).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=7).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 2 2 : (polynomial{1}=rp0{2} /\ zeta_i{1}=counter{2} /\ lAYER{1}=8).
+ wp; call (_ : ={polynomial,zeta_i,lAYER} ==> ={res}).
  - by sim.
  auto => /#.
rcondf {1} 1; first by auto => /#.
inline {2} MLDSAInverseFullView.normalize.
seq 1 2 : (polynomial{1}=rp1{2} /\ ={j}).
+ by auto.
wp.
while (polynomial{1}=rp1{2} /\ ={j}).
+ wp; call (_ : ={a} ==> ={res}); first by sim.
  by auto.
by auto.
qed.

lemma export_internal_equiv :
  equiv [MLDSAInverseTarget.M.mldsa_ref_invntt ~ MLDSAInverseTarget.M.polynomial__invert_ntt_montgomery :
    ={polynomial} ==> ={res}].
proof. proc; inline {1} MLDSAInverseTarget.M.polynomial__invert_ntt_montgomery; by sim. qed.

lemma actual_export_full_equiv :
  equiv [MLDSAInverseTarget.M.mldsa_ref_invntt ~ MLDSAInverseFullView.full :
    polynomial{1}=rp{2} ==> ={res}].
proof.
transitivity MLDSAInverseTarget.M.polynomial__invert_ntt_montgomery
  (={polynomial} ==> ={res})
  (polynomial{1}=rp{2} ==> ={res}).
+ move=> &1 &2 H; exists polynomial{1}; by rewrite H.
+ by move=> &1 &2 &3 />.
+ exact export_internal_equiv.
exact actual_inverse_full_equiv.
qed.

lemma actual_source_full_functional (ap:BArray1024.t) : input_bound ap =>
  hoare [MLDSAInverseTarget.M.mldsa_ref_invntt : polynomial=ap ==>
    exists trace, full_relation ap trace res].
proof.
move=> Hi.
conseq actual_export_full_equiv (MLDSAInverseFullComposition.full_result_functional ap Hi) => //.
by move=> &m H; exists polynomial{m}; move: H=> />.
qed.

lemma actual_source_full_total (ap:BArray1024.t) : input_bound ap =>
  phoare [MLDSAInverseTarget.M.mldsa_ref_invntt : polynomial=ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hi.
conseq MLDSAInverseControl.native_export_control_total (actual_source_full_functional ap Hi).
move=> &hr Harg result; split.
+ move=> [H _]; by split.
move=> [_ H]; by split.
qed.
