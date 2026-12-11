(* Termination and descending counter progress; no coefficient-range premise. *)
require import AllCore IntDiv Ring StdOrder List.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseView.
require MLDSAInverseSource.
import Ring.IntID IntOrder.

lemma reduce_lossless : islossless MLDSAInverseTarget.M.__montgomery_reduce.
proof. proc; islossless. qed.

lemma block_control_total (base width:int) : 0<=width =>
  phoare [MLDSAInverseView.block : start=base /\ len=width ==>
    res.`2=base+width] = 1%r.
proof.
move=> Hw.
proc.
while (start=base /\ len=width /\ limit=base+width /\ base<=j<=base+width)
      (base+width-j); last first.
+ auto => />; smt().
move=> remaining.
wp; call reduce_lossless.
auto => />; smt().
qed.

lemma view_layer_control_total (width count counter:int) :
  0<width => 2*width*count=256 =>
  phoare [MLDSAInverseView.layer : len=width /\ blocks=count /\ zetasctr=counter ==>
    res.`2=counter-count] = 1%r.
proof.
move=> Hw Hn.
have Hcount : 0<count by smt().
have Hw0 : 0<=width by smt().
proc.
while (len=width /\ blocks=count /\ 0<=round<=count /\ zetasctr=counter-round)
      (count-round); last first.
+ auto => />; smt().
move=> remaining.
wp.
ecall (block_control_total start width Hw0).
auto => />; smt().
qed.

lemma layer_control_total (layer width count counter:int) :
  0<width => 2*width*count=256 =>
  (1 `<<` layer)=width => (128 `|>>` layer)=count => count<=counter<=255 =>
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    zeta_i=W64.of_int counter /\ lAYER=layer ==>
    res.`2=W64.of_int (counter-count)] = 1%r.
proof.
move=> Hw Hn Hshift Hrounds Hc.
conseq (MLDSAInverseSource.actual_layer_equiv layer width count counter
  Hw Hn Hshift Hrounds Hc)
  (view_layer_control_total width count counter Hw Hn) => //.
+ move=> &m Hpre; exists (polynomial{m},counter,width,count); smt().
smt().
qed.

lemma level_member8 (i:int):0<=i<8=>i \in [0;1;2;3;4;5;6;7].
proof.
move=> Hi.
have E:Iota.iota_ 0 8=[0;1;2;3;4;5;6;7].
+ by rewrite (Iota.iotaS 0 7) 1:// (Iota.iotaS 1 6) 1://
    (Iota.iotaS 2 5) 1:// (Iota.iotaS 3 4) 1:// (Iota.iotaS 4 3) 1://
    (Iota.iotaS 5 2) 1:// (Iota.iotaS 6 1) 1:// Iota.iota1.
by rewrite -E Iota.mema_iota /=.
qed.

lemma level_metadata (level:int) : 0<=level<8 =>
  (1 `<<` level)=2^level /\ (128 `|>>` level)=2^(7-level) /\
  0<2^level /\ 2*2^level*2^(7-level)=256 /\
  2^(7-level)<=2^(8-level)-1<=255 /\
  (2^(8-level)-1)-2^(7-level)=2^(8-(level+1))-1.
proof.
move=> Hl.
have H:all (fun level=>(1 `<<` level)=2^level /\
  (128 `|>>` level)=2^(7-level) /\ 0<2^level /\
  2*2^level*2^(7-level)=256 /\ 2^(7-level)<=2^(8-level)-1<=255 /\
  (2^(8-level)-1)-2^(7-level)=2^(8-(level+1))-1)
  [0;1;2;3;4;5;6;7] by done.
rewrite allP in H; exact (H level (level_member8 level Hl)).
qed.

lemma uint_increment (w:W64.t) : 0<=W64.to_uint w<256 =>
  W64.to_uint (w+W64.of_int 1)=W64.to_uint w+1.
proof.
move=> Hw.
rewrite W64.to_uintD W64.of_uintK /= modz_small; smt().
qed.

lemma layer_control_call (level:int) :
  phoare [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer :
    lAYER=level /\ zeta_i=W64.of_int (2^(8-level)-1) /\ 0<=level<8 ==>
    res.`2=W64.of_int (2^(8-(level+1))-1)] = 1%r.
proof.
case (0<=level<8) => Hl; last by exfalso => />.
have [Hs [Hc [Hw [Hn [Hctr Hnext]]]]] := level_metadata level Hl.
conseq (layer_control_total level (2^level) (2^(7-level))
  (2^(8-level)-1) Hw Hn Hs Hc Hctr) => />.
move=> &hr Hlevel _ result.
by rewrite Hlevel Hnext.
qed.

lemma native_inverse_control_total :
  islossless MLDSAInverseTarget.M.polynomial__invert_ntt_montgomery.
proof.
proc.
while (0<=W64.to_uint j<=256) (256-W64.to_uint j); last first.
+ wp.
  while (zeta_i=W64.of_int (2^(8-lAYER)-1) /\ 0<=lAYER<=8)
          (8-lAYER); last first.
    * auto => />.
      move=> level; split; first smt().
      move=> Hstop H0 H8 j Hj0 Hj256 Hrem.
      rewrite ultE W64.of_uintK /=; smt().
    move=> remaining.
    wp.
    ecall (layer_control_call lAYER).
    auto => />; smt().
move=> remaining.
wp; call reduce_lossless.
auto => /> &hr Hj0 Hj256 Hult.
have Hjlt : W64.to_uint j{hr}<256 by move: Hult; rewrite ultE W64.of_uintK /=.
rewrite uint_increment 1:/#.
smt().
qed.

lemma native_export_control_total : islossless MLDSAInverseTarget.M.mldsa_ref_invntt.
proof. proc; call native_inverse_control_total; auto. qed.
