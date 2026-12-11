(* Actual extracted HAETAE entry: complete staged semantics, not a CRT theorem. *)
require import AllCore List.
require import BArray1024 HpolyTarget HAETAEFullView.
require import HAETAEFullInstances0 HAETAEFullComposition.
require HAETAEFullSource.

lemma actual_ntt_staged_total (ap : BArray1024.t) :
  Layer0.input_bound ap =>
  phoare [HpolyTarget.M._poly_ntt : rp=ap ==>
    exists trace, full_relation ap trace res] = 1%r.
proof.
move=> Hinput.
by conseq HAETAEFullSource.factor_actual_ntt_full
  (full_result_total ap Hinput) => /#.
qed.
