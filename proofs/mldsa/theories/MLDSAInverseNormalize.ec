require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseArithmetic MLDSAInverseFullView.
require MLDSAInverseLayer MLDSAInverseControl.
import Ring.IntID IntOrder.

op observe (a:BArray1024.t) (i:int) = W32.to_sint (BArray1024.get32 a i).
op input_bound (a:BArray1024.t) =
  forall i, 0<=i<256 => -2145386752<=observe a i<2145386752.
op output_bound (a:BArray1024.t) =
  forall i, 0<=i<256 => -8380417<=observe a i<8380417.
op normalized (a out:BArray1024.t) =
  forall i, 0<=i<256 => observe out i %% 8380417=(observe a i*16382) %% 8380417.
op prefix (ap a:BArray1024.t) (stop:int) =
  (forall i, 0<=i<stop => -8380417<=observe a i<8380417 /\
    observe a i %% 8380417=(observe ap i*16382) %% 8380417) /\
  (forall i, stop<=i<256 => observe a i=observe ap i).

lemma prefix_step (ap a:BArray1024.t) (j:int) (t:W32.t) :
  0<=j<256 => prefix ap a j =>
  -8380417<=W32.to_sint t<8380417 =>
  W32.to_sint t %% 8380417=(observe a j*16382) %% 8380417 =>
  prefix ap (BArray1024.set32 a j t) (j+1).
proof.
move=> Hj [Hdone Hkeep] Hb Hc.
have Ej:=Hkeep j _; first smt().
split.
+ move=> i Hi; rewrite /observe MLDSAInverseLayer.get_set32 1:Hj.
  case (j=i) => Eji.
  - rewrite -Eji /=; split; first exact Hb.
    by rewrite Hc Ej.
  apply Hdone; smt().
move=> i Hi; rewrite /observe MLDSAInverseLayer.get_set32 1:Hj ifF 1:/#.
apply Hkeep; smt().
qed.

lemma normalize_functional (ap:BArray1024.t) : input_bound ap =>
  hoare [MLDSAInverseFullView.normalize : rp=ap ==>
    output_bound res /\ normalized ap res].
proof.
move=> Ha; proc.
while (0<=W64.to_uint j<=256 /\ prefix ap rp (W64.to_uint j)); last first.
+ auto => />.
  split; first smt().
  move=> j0 rp0 Hexit Hj0 Hj256 Hdone Hkeep.
  have Ej:W64.to_uint j0=256 by move: Hexit; rewrite ultE W64.of_uintK /=; smt().
  split.
  - move=> i Hi; have [Hb _]:=Hdone i _; first smt().
    exact Hb.
  move=> i Hi; have [_ Hc]:=Hdone i _; first smt().
  exact Hc.
wp; ecall (MLDSAInverseArithmetic.target_reduce_exact (W64.to_sint coefficient64)).
wp; skip => /> &hr Hj0 Hj256 Hdone Hkeep Hloop.
rewrite MLDSAInverseArithmetic.signed_final_product.
move=> t Ht.
have Hj:0<=W64.to_uint j{hr}<256 by move: Hloop; rewrite ultE W64.of_uintK /=; smt().
have Ej:=Hkeep (W64.to_uint j{hr}) _; first smt().
have Hinput:-2145386752<=observe rp{hr} (W64.to_uint j{hr})<2145386752.
+ rewrite Ej; apply Ha; exact Hj.
have [Hb Hc]:=MLDSAInverseArithmetic.final_multiply_correct
  (observe rp{hr} (W64.to_uint j{hr})) Hinput.
have Et:W32.to_sint t=MLDSAInverseArithmetic.red
  (41978*observe rp{hr} (W64.to_uint j{hr})).
+ rewrite Ht /observe; congr; ring.
rewrite MLDSAInverseControl.uint_increment 1:Hj.
split; first smt().
have Hnext:=prefix_step ap rp{hr} (W64.to_uint j{hr}) t Hj _ _ _.
+ by split.
+ by rewrite Et.
+ by rewrite Et.
have [Hnew Hremain]:=Hnext.
split.
+ move=> i Hi0 Hi1.
  have [[Hlo Hhi] Heq]:=Hnew i _; first by split.
  split.
  - split; first exact Hlo.
    by move=> _.
  exact Heq.
move=> i Hi0 Hi1; apply Hremain; by split.
qed.

lemma normalize_lossless : islossless MLDSAInverseFullView.normalize.
proof.
proc.
while (0<=W64.to_uint j<=256) (256-W64.to_uint j); last first.
+ auto => />.
  move=> j0 Hj0 Hj256 Hrem.
  rewrite ultE W64.of_uintK /=; smt().
move=> remaining.
wp; call MLDSAInverseArithmetic.target_reduce_lossless.
auto => /> &hr Hj0 Hj256 Hult.
have Hj:0<=W64.to_uint j{hr}<256 by move: Hult; rewrite ultE W64.of_uintK /=; smt().
rewrite MLDSAInverseControl.uint_increment 1:Hj; smt().
qed.

lemma normalize_total (ap:BArray1024.t) : input_bound ap =>
  phoare [MLDSAInverseFullView.normalize : rp=ap ==>
    output_bound res /\ normalized ap res] = 1%r.
proof. move=> H; by conseq normalize_lossless (normalize_functional ap H). qed.

lemma normalize_call (ap:BArray1024.t) :
  hoare [MLDSAInverseFullView.normalize : rp=ap /\ input_bound ap ==>
    output_bound res /\ normalized ap res].
proof.
case (input_bound ap) => H; last by exfalso => /#.
by conseq (normalize_functional ap H) => /#.
qed.
