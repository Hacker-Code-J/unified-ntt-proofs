(* M21 H2 amendment 1: termination (losslessness) of the unrolled translation and
   total correctness of the NTRU+864 product (phoare = 1). *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray1728 H2Target H2Common H2ForwardStage1 H2ProductCore H2UProduct.
import Ring.IntID IntOrder.

lemma inc_lt (i s : W64.t) : W64.to_uint i < W64.to_uint s => W64.to_uint (i + W64.one) = W64.to_uint i + 1.
proof.
move=> H.
have O : W64.to_uint W64.one = 1 by done.
rewrite W64.to_uintD_small O //.
have := W64.to_uint_cmp s; smt().
qed.

lemma mul_ll : islossless H2Target.M.__mul_i16 by proc; auto.
lemma mont_ll : islossless H2Target.M.__montgomery_reduce by proc; auto.
lemma barrett_ll : islossless H2Target.M.__barrett_reduce by proc; auto.
lemma fqmul_ll : islossless H2Target.M.__fqmul by proc; inline *; auto.

lemma fwd_r3_144_ll : islossless H2Target.M.__fwd_r3_144.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r3_48_ll : islossless H2Target.M.__fwd_r3_48.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_24_ll : islossless H2Target.M.__fwd_r2_24.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_12_ll : islossless H2Target.M.__fwd_r2_12.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_6_ll : islossless H2Target.M.__fwd_r2_6.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r2_3_ll : islossless H2Target.M.__fwd_r2_3.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_3_ll : islossless H2Target.M.__inv_r2_3.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_6_ll : islossless H2Target.M.__inv_r2_6.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_12_ll : islossless H2Target.M.__inv_r2_12.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r2_24_ll : islossless H2Target.M.__inv_r2_24.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r3_48_ll : islossless H2Target.M.__inv_r3_48.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma inv_r3_144_ll : islossless H2Target.M.__inv_r3_144.
proof.
proc; while true (W64.to_uint stop - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  by have := inc_lt i{hr} stop{hr} _; [rewrite -ultE | smt()].
by auto => /> /#.
qed.

lemma fwd_r3_layer_144_ll : islossless H2Target.M._fwd_r3_layer_144.
proof. by proc; do! (wp; call fwd_r3_144_ll); auto. qed.

lemma fwd_r3_layer_48_ll : islossless H2Target.M._fwd_r3_layer_48.
proof. by proc; do! (wp; call fwd_r3_48_ll); auto. qed.

lemma fwd_r2_layer_24_ll : islossless H2Target.M._fwd_r2_layer_24.
proof. by proc; do! (wp; call fwd_r2_24_ll); auto. qed.

lemma fwd_r2_layer_12_ll : islossless H2Target.M._fwd_r2_layer_12.
proof. by proc; do! (wp; call fwd_r2_12_ll); auto. qed.

lemma fwd_r2_layer_6_ll : islossless H2Target.M._fwd_r2_layer_6.
proof. by proc; do! (wp; call fwd_r2_6_ll); auto. qed.

lemma fwd_r2_layer_3_ll : islossless H2Target.M._fwd_r2_layer_3.
proof. by proc; do! (wp; call fwd_r2_3_ll); auto. qed.

lemma inv_r2_layer_3_ll : islossless H2Target.M._inv_r2_layer_3.
proof. by proc; do! (wp; call inv_r2_3_ll); auto. qed.

lemma inv_r2_layer_6_ll : islossless H2Target.M._inv_r2_layer_6.
proof. by proc; do! (wp; call inv_r2_6_ll); auto. qed.

lemma inv_r2_layer_12_ll : islossless H2Target.M._inv_r2_layer_12.
proof. by proc; do! (wp; call inv_r2_12_ll); auto. qed.

lemma inv_r2_layer_24_ll : islossless H2Target.M._inv_r2_layer_24.
proof. by proc; do! (wp; call inv_r2_24_ll); auto. qed.

lemma inv_r3_layer_48_ll : islossless H2Target.M._inv_r3_layer_48.
proof. by proc; do! (wp; call inv_r3_48_ll); auto. qed.

lemma inv_r3_layer_144_ll : islossless H2Target.M._inv_r3_layer_144.
proof. by proc; do! (wp; call inv_r3_144_ll); auto. qed.

lemma ntt_ll : islossless H2Target.M._poly_ntt.
proof.
proc.
do! (call fwd_r2_layer_3_ll || call fwd_r2_layer_6_ll || call fwd_r2_layer_12_ll || call fwd_r2_layer_24_ll ||
     call fwd_r3_layer_48_ll || call fwd_r3_layer_144_ll).
while true (432 - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 432 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt().
qed.

lemma invntt_ll : islossless H2Target.M._poly_invntt.
proof.
proc.
while true (432 - W64.to_uint i).
+ move=> z; inline *; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 432 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
wp; do! (call inv_r3_layer_144_ll || call inv_r3_layer_48_ll || call inv_r2_layer_24_ll || call inv_r2_layer_12_ll ||
         call inv_r2_layer_6_ll || call inv_r2_layer_3_ll).
by auto => /> i Hv; rewrite ultE uint_small //; smt().
qed.

lemma basemul3_ll : islossless H2Target.M.__basemul3.
proof. by proc; inline *; auto. qed.

lemma basemul_ll : islossless H2Target.M._poly_basemul.
proof.
proc.
while true (144 - W64.to_uint i).
+ move=> z; wp; call basemul3_ll; wp; call basemul3_ll; auto => /> &hr Hlt.
  have Hi : W64.to_uint i{hr} < 144 by move: Hlt; rewrite ultE uint_small.
  rewrite w64_inc 1:/#; smt().
by auto => /> i Hv; rewrite ultE uint_small //; smt().
qed.

lemma product_ll : islossless H2ProdU.mul.
proof. by proc; call invntt_ll; call basemul_ll; call ntt_ll; call ntt_ll; auto. qed.

lemma product_total_u (A B : BArray1728.t) : in_q A => in_q B =>
  phoare [H2ProdU.mul : a = A /\ b = B ==> product_post A B res] = 1%r.
proof.
move=> HA HB.
by conseq product_ll (product_hoare_u A B HA HB) => /#.
qed.
