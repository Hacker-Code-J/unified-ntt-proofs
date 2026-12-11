(* Word-control refinement for the actual descending inverse twiddle index. *)
require import AllCore IntDiv Ring StdOrder.
from Jasmin require import JWord JModel_x86.
require import BArray1024 MLDSAInverseTarget MLDSAInverseView.
import Ring.IntID IntOrder.

lemma uint_small (x:int) : 0<=x<18446744073709551616 =>
  W64.to_uint (W64.of_int x)=x.
proof. by move=> Hx; rewrite W64.of_uintK modz_small. qed.

lemma ult_small (x y:int) :
  0<=x<18446744073709551616 => 0<=y<18446744073709551616 =>
  (W64.of_int x \ult W64.of_int y) = (x<y).
proof. by move=> Hx Hy; rewrite ultE !uint_small. qed.

lemma geometry_bounds (width count:int) :
  0<width => 2*width*count=256 => 0<width<=128 /\ 0<count<=128.
proof. smt(). qed.

lemma block_geometry (width count i:int) :
  0<width => 2*width*count=256 => 0<=i<count =>
  0<=2*width*i /\ 2*width*i+2*width<=256.
proof.
move=> Hw Hn Hi; split.
+ apply IntOrder.mulr_ge0; smt().
have H : 2*width*(i+1)<=2*width*count.
+ apply IntOrder.ler_wpmul2l; smt().
smt().
qed.

lemma actual_layer_equiv (layer width count initial:int) :
  0<width => 2*width*count=256 =>
  (1 `<<` layer)=width => (128 `|>>` layer)=count =>
  count<=initial<=255 =>
  equiv [MLDSAInverseTarget.M.polynomial____invert_ntt_at_layer ~ MLDSAInverseView.layer :
    polynomial{1}=rp{2} /\ zeta_i{1}=W64.of_int initial /\ lAYER{1}=layer /\
    zetasctr{2}=initial /\ len{2}=width /\ blocks{2}=count ==>
    res{1}.`1=res{2}.`1 /\ res{1}.`2=W64.of_int res{2}.`2].
proof.
move=> Hw Hn Hshift Hrounds Hinitial.
have [Hwidth Hcount] := geometry_bounds width count Hw Hn.
proc.
inline {2} MLDSAInverseView.block.
wp.
while (polynomial{1}=rp{2} /\ round{1}=W64.of_int round{2} /\
       zeta_i{1}=W64.of_int zetasctr{2} /\ zetasctr{2}=initial-round{2} /\
       0<=round{2}<=count /\ sTEP{1}=width /\ rOUNDS{1}=count /\
       len{2}=width /\ blocks{2}=count /\
       zetas{1}=MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R); last first.
+ auto => />.
  smt(ult_small).
wp.
while (polynomial{1}=rp0{2} /\ offset{1}=W64.of_int j{2} /\
       bound{1}=W64.of_int limit{2} /\
       round{1}=W64.of_int round{2} /\ 0<=round{2}<count /\
       zeta_i{1}=W64.of_int zetasctr{2} /\ zetasctr{2}=initial-round{2}-1 /\
       2*width*round{2}<=j{2}<=limit{2} /\ limit{2}=2*width*round{2}+width /\
       0<=2*width*round{2} /\ 2*width*round{2}+2*width<=256 /\
       sTEP{1}=width /\ rOUNDS{1}=count /\ len{2}=width /\ blocks{2}=count /\
       len0{2}=width /\
       zeta_word0{2}=BArray1024.get32 MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R zetasctr{2} /\
       zetas{1}=MLDSAInverseTarget.zETAS_TIMES_MONTGOMERY_R); last first.
+ auto => /> &2 Hr0 Hr1 Hult Hrlt.
  have Hg := block_geometry width count round{2} Hw Hn _; first smt().
  have E : round{2}*width*2=2*width*round{2} by ring.
  rewrite E.
  smt(ult_small).
wp.
call (_ : ={a} ==> ={res}); first by sim.
wp; skip => />.
move=> &2 Hr0 Hr1 Hjlo Hjhi Hbase0 Hbase256 Hult Hloop.
rewrite (uint_small j{2} _) 1:/#
  (uint_small (j{2}+width) _) 1:/#
  (uint_small (initial-round{2}-1) _) 1:/# /=.
smt(ult_small).
qed.
