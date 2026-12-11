(* Actual final Barrett pass: residue preservation and a noncentered bound. *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray512 MLKEMRefTarget MLKEMArithmetic MLKEMLayer.

op normalized (ap out:BArray512.t) =
  forall i, 0<=i<256 => observe out i %% 3329 = observe ap i %% 3329.
op output_bound (out:BArray512.t) =
  forall i, 0<=i<256 => 0<=observe out i<3330.
op reduced_prefix (ap out:BArray512.t) (stop:int) =
  (forall i, 0<=i<stop => 0<=observe out i<3330 /\
    observe out i %% 3329 = observe ap i %% 3329) /\
  (forall i, stop<=i<256 => observe out i=observe ap i).

lemma reduced_prefix_step (ap a:BArray512.t) (j:int) (t:W16.t) :
  0<=j<256 => reduced_prefix ap a j =>
  0<=W16.to_sint t<3330 =>
  W16.to_sint t %% 3329=observe a j %% 3329 =>
  reduced_prefix ap (BArray512.set16 a j t) (j+1).
proof.
move=> Hj [Hdone Hkeep] Hbound Hcong.
have Ej := Hkeep j _; first smt().
split.
+ move=> i Hi.
  rewrite /observe get_set16 1:Hj.
  case (j=i) => Eji.
  - rewrite -Eji /=.
    split; first exact Hbound.
    by rewrite Hcong Ej.
  have H := Hdone i _; first smt().
  exact H.
move=> i Hi.
rewrite /observe get_set16 1:Hj ifF 1:/#.
apply Hkeep; smt().
qed.

lemma barrett_call (a0:W16.t) :
  hoare [MLKEMRefTarget.M.__barrett_reduce : a=a0 ==>
    0<=W16.to_sint res<3330 /\
    W16.to_sint res %% 3329=W16.to_sint a0 %% 3329].
proof.
have H := W16.to_sint_cmp a0.
have Hb : -32768<=W16.to_sint a0<32768 by move: H; simplify; smt().
by conseq (MLKEMArithmetic.barrett_correct (W16.to_sint a0) Hb) => /#.
qed.

lemma reduce_functional (ap:BArray512.t) :
  hoare [MLKEMRefTarget.M.__poly_reduce : rp=ap ==>
    normalized ap res /\ output_bound res].
proof.
proc.
while (0<=j<=256 /\ reduced_prefix ap rp j); last first.
+ auto => />.
  split; first smt().
  move=> j0 rp0 Hexit Hj0 Hj1 Hdone Hkeep.
  have Ej : j0=256 by smt().
  split.
  - move=> i Hi; have [_ H] := Hdone i _; first smt().
    exact H.
  move=> i Hi; have [H _] := Hdone i _; first smt().
  exact H.
wp.
ecall (barrett_call t).
wp; skip => /> &hr Hj0 Hj1 Hdone Hkeep Hloop.
move=> result Hlower Hupper Hcong.
have Hp : reduced_prefix ap rp{hr} j{hr} by split; assumption.
have Hnext := reduced_prefix_step ap rp{hr} j{hr} result _ Hp _ Hcong;
  first 2 smt().
split; first smt().
move: Hnext; rewrite /reduced_prefix; smt().
qed.

lemma reduce_lossless : islossless MLKEMRefTarget.M.__poly_reduce.
proof.
proc.
while (0<=j<=256) (256-j); last by auto => /#.
move=> remaining.
wp; call MLKEMArithmetic.barrett_lossless.
auto => /#.
qed.

lemma reduce_total (ap:BArray512.t) :
  phoare [MLKEMRefTarget.M.__poly_reduce : rp=ap ==>
    normalized ap res /\ output_bound res] = 1%r.
proof. by conseq reduce_lossless (reduce_functional ap). qed.
