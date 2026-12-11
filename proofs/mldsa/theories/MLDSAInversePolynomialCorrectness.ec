(* Actual pinned scalar inverse: polynomial evaluation input -> R-scaled coefficients. *)
require import AllCore IntDiv List.
from Jasmin require import JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseFullSpec MLDSAInversePolynomialBridge.
require MLDSAInverseFullSource.

lemma actual_inverse_polynomial_total (ap:BArray1024.t) (coeff:int -> int) :
  input_bound ap => input_evaluations ap coeff =>
  phoare [MLDSAInverseTarget.M.mldsa_ref_invntt : polynomial=ap ==>
    coefficient_result coeff res] = 1%r.
proof.
move=> Hinput Heval.
conseq (_ : _ ==> exists trace, full_relation ap trace res : >=1%r).
+ move=> &hr Harg result [trace Htrace].
  exact (full_relation_polynomial ap result trace coeff Htrace Heval).
by conseq (MLDSAInverseFullSource.actual_source_full_total ap Hinput).
qed.
