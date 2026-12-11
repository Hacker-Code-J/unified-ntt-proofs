require import AllCore IntDiv List.
from Jasmin require import JWord JModel_x86.
require import BArray512 MLKEMRefTarget MLKEMLayerView MLKEMLayer MLKEMFullView.

(* Only the bound-independent control theorem is used from this clone.
   No coefficient bound or whole-transform correctness premise is required. *)
clone LayerBounds as Control with
  op input_limit <- 4096,
  op output_limit <- 7425.

(* The iterator is a verification view of the actual outer source loop. *)
module MLKEMFullSourceView = {
  proc iterator(rp:BArray512.t, counter:int, width:int) : BArray512.t = {
    while (2 <= width) {
      (rp,counter,width) <@ MLKEMLayerView.layer(rp,counter,width);
    }
    return rp;
  }
  proc full_iter(rp:BArray512.t) : BArray512.t = {
    rp <@ iterator(rp,0,128);
    rp <@ MLKEMRefTarget.M.__poly_reduce(rp);
    return rp;
  }
}.

lemma layer_control (width count counter:int) :
  0<width => 2*width*count=256 =>
  hoare [MLKEMLayerView.layer : len=width /\ zetasctr=counter ==>
    res.`2=counter+count /\ res.`3=width%/2].
proof.
move=> Hw Hn.
by conseq (Control.layer_control_total width count counter Hw Hn).
qed.

lemma layer_refl_control (width count counter:int) :
  0<width => 2*width*count=256 =>
  equiv [MLKEMLayerView.layer ~ MLKEMLayerView.layer :
    ={rp,len,zetasctr} /\ len{1}=width /\ zetasctr{1}=counter ==>
    ={res} /\ res{1}.`2=counter+count /\ res{1}.`3=width%/2].
proof.
move=> Hw Hn.
conseq (_ : ={rp,len,zetasctr} ==> ={res}) (layer_control width count counter Hw Hn) => //.
by sim.
qed.

(* Inline one parameterized layer body under the original outer loop. *)
lemma factor_actual_ntt_iterator :
  equiv [MLKEMRefTarget.M._poly_ntt ~ MLKEMFullSourceView.full_iter :
    ={rp} ==> ={res}].
proof.
proc.
inline {2} MLKEMFullSourceView.iterator MLKEMLayerView.layer MLKEMLayerView.block.
wp.
call (_ : ={rp} ==> ={res}); first by sim.
wp.
while (rp{1}=rp0{2} /\ zetasctr{1}=counter{2} /\ len{1}=width{2} /\
       zetasp{1}=MLKEMRefTarget.jzetas).
+ wp.
  while (rp{1}=rp1{2} /\ zetasctr{1}=zetasctr{2} /\ len{1}=len{2} /\
         start{1}=start{2} /\ zetasp{1}=zetasp{2} /\ zetasp{1}=MLKEMRefTarget.jzetas).
  - wp.
    while (rp{1}=rp2{2} /\ zetasctr{1}=zetasctr{2} /\ len{1}=len{2} /\
           start{1}=start{2} /\ j{1}=j0{2} /\ cmp{1}=cmp{2} /\
           zeta_0{1}=zeta_00{2} /\ len{1}=len0{2} /\ zetasp{1}=zetasp{2} /\
           zetasp{1}=MLKEMRefTarget.jzetas).
    + inline MLKEMRefTarget.M.__fqmul.
      auto => /#.
    + auto => /#.
  - auto => /#.
+ auto => /#.
qed.
(* Peel seven layers, check the width-two stopping boundary, then preserve
   the actual final Barrett reduction call on both sides. *)
lemma iterator_seven_layers :
  equiv [MLKEMFullSourceView.full_iter ~ MLKEMFullView.full :
    ={rp} ==> ={res}].
proof.
proc.
inline {1} MLKEMFullSourceView.iterator.
inline {2} MLKEMFullView.full_trace.
seq 3 4 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=0 /\ width{1}=128).
+ auto.
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=1 /\ width{1}=64).
+ wp; call (layer_refl_control 128 1 0 _ _); auto => />; smt().
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=3 /\ width{1}=32).
+ wp; call (layer_refl_control 64 2 1 _ _); auto => />; smt().
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=7 /\ width{1}=16).
+ wp; call (layer_refl_control 32 4 3 _ _); auto => />; smt().
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=15 /\ width{1}=8).
+ wp; call (layer_refl_control 16 8 7 _ _); auto => />; smt().
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=31 /\ width{1}=4).
+ wp; call (layer_refl_control 8 16 15 _ _); auto => />; smt().
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=63 /\ width{1}=2).
+ wp; call (layer_refl_control 4 32 31 _ _); auto => />; smt().
unroll {1} 1.
rcondt {1} 1; first by auto => /#.
seq 1 2 : (rp0{1}=rp0{2} /\ counter{1}=counter0{2} /\ width{1}=width0{2} /\
           counter{1}=127 /\ width{1}=1).
+ wp; call (layer_refl_control 2 64 63 _ _); auto => />; smt().
rcondf {1} 1; first by auto => /#.
wp; call (_ : ={rp} ==> ={res}); first by sim.
by auto => /#.
qed.

(* Complete source equivalence. Polynomial/CRT semantics are a separate
   specification obligation, not a premise or conclusion of this lemma. *)
lemma factor_actual_ntt_full :
  equiv [MLKEMRefTarget.M._poly_ntt ~ MLKEMFullView.full :
    ={rp} ==> ={res}].
proof.
transitivity MLKEMFullSourceView.full_iter
  (={rp} ==> ={res}) (={rp} ==> ={res}).
+ by move=> &1 &2 Hr; exists rp{2}.
+ by move=> &1 &2 &3 />.
+ exact factor_actual_ntt_iterator.
exact iterator_seven_layers.
qed.

lemma export_internal_equiv :
  equiv [MLKEMRefTarget.M.mlkem_ref_ntt ~ MLKEMRefTarget.M._poly_ntt :
    polynomial{1}=rp{2} ==> ={res}].
proof.
proc; inline {1} MLKEMRefTarget.M._poly_ntt.
by sim.
qed.

lemma actual_export_full_equiv :
  equiv [MLKEMRefTarget.M.mlkem_ref_ntt ~ MLKEMFullView.full :
    polynomial{1}=rp{2} ==> ={res}].
proof.
transitivity MLKEMRefTarget.M._poly_ntt
  (polynomial{1}=rp{2} ==> ={res}) (={rp} ==> ={res}).
+ by move=> &1 &2 H; exists rp{2}.
+ by move=> &1 &2 &3 />.
+ exact export_internal_equiv.
exact factor_actual_ntt_full.
qed.
