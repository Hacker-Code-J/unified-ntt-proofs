(* M22 H3 (port of M21 H2 amendment-1 composition): termination (losslessness) of the unrolled translation and
   total correctness of the NTRU+1152 product (phoare = 1). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target H3Common H3ForwardStage1 H3ProductCore H3UProduct.
import Ring.IntID IntOrder.

lemma inc_lt (i s : W64.t) : W64.to_uint i < W64.to_uint s => W64.to_uint (i + W64.one) = W64.to_uint i + 1.
proof.
move=> H.
have O : W64.to_uint W64.one = 1 by done.
rewrite W64.to_uintD_small O //.
have := W64.to_uint_cmp s; smt().
qed.

lemma mul_ll : islossless H3Target.M.__mul_i16 by proc; auto.
lemma mont_ll : islossless H3Target.M.__montgomery_reduce by proc; auto.
lemma barrett_ll : islossless H3Target.M.__barrett_reduce by proc; auto.
lemma fqmul_ll : islossless H3Target.M.__fqmul by proc; inline *; auto.

lemma fwd_r3_192_ll : islossless H3Target.M.__fwd_r3_192.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r3_64_ll : islossless H3Target.M.__fwd_r3_64.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_32_ll : islossless H3Target.M.__fwd_r2_32.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_16_ll : islossless H3Target.M.__fwd_r2_16.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_8_ll : islossless H3Target.M.__fwd_r2_8.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_4_ll : islossless H3Target.M.__fwd_r2_4.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_4_ll : islossless H3Target.M.__inv_r2_4.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_8_ll : islossless H3Target.M.__inv_r2_8.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_16_ll : islossless H3Target.M.__inv_r2_16.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_32_ll : islossless H3Target.M.__inv_r2_32.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r3_64_ll : islossless H3Target.M.__inv_r3_64.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r3_192_ll : islossless H3Target.M.__inv_r3_192.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r3_layer_192_ll : islossless H3Target.M._fwd_r3_layer_192.
proof. by proc; do! (wp; call fwd_r3_192_ll); auto. qed.

lemma fwd_r3_layer_64_ll : islossless H3Target.M._fwd_r3_layer_64.
proof. by proc; do! (wp; call fwd_r3_64_ll); auto. qed.

lemma fwd_r2_layer_32_ll : islossless H3Target.M._fwd_r2_layer_32.
proof. by proc; do! (wp; call fwd_r2_32_ll); auto. qed.

lemma fwd_r2_layer_16_ll : islossless H3Target.M._fwd_r2_layer_16.
proof. by proc; do! (wp; call fwd_r2_16_ll); auto. qed.

lemma fwd_r2_layer_8_ll : islossless H3Target.M._fwd_r2_layer_8.
proof. by proc; do! (wp; call fwd_r2_8_ll); auto. qed.

lemma fwd_r2_layer_4_ll : islossless H3Target.M._fwd_r2_layer_4.
proof. by proc; do! (wp; call fwd_r2_4_ll); auto. qed.

lemma inv_r2_layer_4_ll : islossless H3Target.M._inv_r2_layer_4.
proof. by proc; do! (wp; call inv_r2_4_ll); auto. qed.

lemma inv_r2_layer_8_ll : islossless H3Target.M._inv_r2_layer_8.
proof. by proc; do! (wp; call inv_r2_8_ll); auto. qed.

lemma inv_r2_layer_16_ll : islossless H3Target.M._inv_r2_layer_16.
proof. by proc; do! (wp; call inv_r2_16_ll); auto. qed.

lemma inv_r2_layer_32_ll : islossless H3Target.M._inv_r2_layer_32.
proof. by proc; do! (wp; call inv_r2_32_ll); auto. qed.

lemma inv_r3_layer_64_ll : islossless H3Target.M._inv_r3_layer_64.
proof. by proc; do! (wp; call inv_r3_64_ll); auto. qed.

lemma inv_r3_layer_192_ll : islossless H3Target.M._inv_r3_layer_192.
proof. by proc; do! (wp; call inv_r3_192_ll); auto. qed.

lemma ntt_ll : islossless H3Target.M._poly_ntt.
proof.
proc.
do! (call fwd_r2_layer_4_ll || call fwd_r2_layer_8_ll || call fwd_r2_layer_16_ll || call fwd_r2_layer_32_ll ||
     call fwd_r3_layer_64_ll || call fwd_r3_layer_192_ll).
while true (576 - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 576 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt().
qed.

lemma invntt_ll : islossless H3Target.M._poly_invntt.
proof.
proc.
while true (576 - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 576 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
wp; do! (call inv_r3_layer_192_ll || call inv_r3_layer_64_ll || call inv_r2_layer_32_ll || call inv_r2_layer_16_ll ||
         call inv_r2_layer_8_ll || call inv_r2_layer_4_ll).
by auto => /> i Hv; rewrite ultE uint_small //; smt().
qed.

lemma basemul4_ll : islossless H3Target.M.__basemul4.
proof. by proc; inline *; auto. qed.

lemma basemul_ll : islossless H3Target.M._poly_basemul.
proof.
proc.
while true (144 - W64.to_uint i).
+ move=> z; wp; call basemul4_ll; wp; call basemul4_ll; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 144 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt().
qed.

lemma product_ll : islossless H3ProdU.mul.
proof. by proc; call invntt_ll; call basemul_ll; call ntt_ll; call ntt_ll; auto. qed.

lemma product_total_u (A B : BArray2304.t) : in_q A => in_q B =>
  phoare [H3ProdU.mul : a = A /\ b = B ==> product_post A B res] = 1%r.
proof.
move=> HA HB.
by conseq product_ll (product_hoare_u A B HA HB) => /#.
qed.
