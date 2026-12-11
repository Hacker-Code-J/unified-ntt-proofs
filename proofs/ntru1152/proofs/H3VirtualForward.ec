(* M22 H3 (stride port of M21 H2) adapter: pure forward split tree of NTRU+1152 over integer functions.
   Layer relations (sfwd / tfwd / Radix2ButterflyAlgebra.forward_stage) with the
   integer table zdec, their stride-3 remainder meaning at every leaf, and a
   constructive virtual trace of an arbitrary coefficient function. *)
require import AllCore IntDiv Ring StdOrder.
require import PolynomialBlock StridedRemainder MixedInverse Radix2ButterflyAlgebra.
require import H2TernaryEval H2ListCheck H2LeafPoints H2LeafPaths H3TableBridge.
import Ring.IntID IntOrder.

op p1rel (a c : int -> int) =
  forall i, 0 <= i < 576 => sfwd 3457 (zdec 1) (1 - zdec 1) (a i) (a (i + 576)) (c i) (c (i + 576)).
op p3rel (a c : int -> int) (s k0 cnt : int) =
  forall b i, 0 <= b < cnt => 0 <= i < s =>
    tfwd 3457 (zdec (k0 + 2 * b)) (zdec (k0 + 2 * b + 1)) 2734
      (a (3 * s * b + i)) (a (3 * s * b + i + s)) (a (3 * s * b + i + 2 * s))
      (c (3 * s * b + i)) (c (3 * s * b + i + s)) (c (3 * s * b + i + 2 * s)).
op p2rel (a c : int -> int) (s k0 cnt : int) = forward_stage 3457 s cnt (fun b => zdec (k0 + b)) a c.

lemma pcongr (x y r1 r2 : int) : (r1 - r2) %% 3457 = 0 => (x + r1 * y) %% 3457 = (x + r2 * y) %% 3457.
proof.
move=> H; apply back.
have -> : x + r1 * y - (x + r2 * y) = y * (r1 - r2) by ring.
by apply mul0.
qed.

lemma pr2_comp (a c : int -> int) (s k0 cnt b t g r rt : int) :
  0 < s => s %% 4 = 0 => 0 <= b < cnt => (t = 0 \/ t = 1) => 0 <= r < 4 =>
  p2rel a c s k0 cnt =>
  (rt - (if t = 0 then zdec (k0 + b) else - zdec (k0 + b))) %% 3457 = 0 =>
  (g ^ (s %/ 4) - rt) %% 3457 = 0 =>
  component_eval c (2 * s * b + s * t) (s %/ 4) 4 r g %% 3457 =
  component_eval a (2 * s * b) (2 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hb Ht Hr Hrel Hrt Hg.
have E3 : 4 * (s %/ 4) = s by smt(divz_eq).
apply (component_binary_evaluation a c (2 * s * b) (2 * s * b + s * t) (s %/ 4) 4 rt g r 3457).
+ smt(divz_ge0).
+ move=> i Hi.
  have Hp : 0 <= 4 * i + r < s by smt().
  have := Hrel b (4 * i + r) Hb Hp; rewrite /forward_pair /= => [[Hu Hv]].
  rewrite E3.
  have Ia : 2 * s * b + 4 * i + r = 2 * s * b + (4 * i + r) by ring.
  have Ib : 2 * s * b + s + 4 * i + r = 2 * s * b + s + (4 * i + r) by ring.
  rewrite Ia Ib.
  case (t = 0) => T.
  - rewrite T /= Ia Hu; move: Hrt; rewrite T /= => Hrt.
    by rewrite (pcongr _ _ rt (zdec (k0 + b))).
  have T1 : t = 1 by smt().
  rewrite T1 /= Ib Hv; move: Hrt; rewrite T1 /= => Hrt.
  rewrite (pcongr _ _ rt (- zdec (k0 + b))) //.
  by rewrite (_ : a (2 * s * b + (4 * i + r)) - zdec (k0 + b) * a (2 * s * b + s + (4 * i + r)) =
                  a (2 * s * b + (4 * i + r)) + (- zdec (k0 + b)) * a (2 * s * b + s + (4 * i + r))) 1:#ring.
by apply back.
qed.

lemma pr3_comp (a c : int -> int) (s k0 cnt b t g r r0 r1 r2 : int) :
  0 < s => s %% 4 = 0 => 0 <= b < cnt => 0 <= t < 3 => 0 <= r < 4 =>
  p3rel a c s k0 cnt =>
  (zdec (k0 + 2 * b + 1) - zdec (k0 + 2 * b) * zdec (k0 + 2 * b)) %% 3457 = 0 =>
  (r0 - zdec (k0 + 2 * b)) %% 3457 = 0 =>
  (r1 - 2734 * zdec (k0 + 2 * b)) %% 3457 = 0 =>
  (r2 - 2734 * 2734 * zdec (k0 + 2 * b)) %% 3457 = 0 =>
  (g ^ (s %/ 4) - (if t = 0 then r0 else if t = 1 then r1 else r2)) %% 3457 = 0 =>
  component_eval c (3 * s * b + s * t) (s %/ 4) 4 r g %% 3457 =
  component_eval a (3 * s * b) (3 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hb Ht Hr Hrel HZ H0 H1 H2 Hg.
have E3 : 4 * (s %/ 4) = s by smt(divz_eq).
apply (component_ternary_evaluation a c (3 * s * b) (3 * s * b + s * t) (s %/ 4) 4
  (if t = 0 then r0 else if t = 1 then r1 else r2) g r 3457).
+ smt(divz_ge0).
+ move=> i Hi.
  have Hp : 0 <= 4 * i + r < s by smt().
  have Hf := Hrel b (4 * i + r) Hb Hp.
  have [U0 [U1 U2]] := tfwd_eval _ _ _ _ _ _ _ _ _ _ r0 r1 r2 _ HZ H0 H1 H2 Hf; first done.
  rewrite (_ : 2 * 4 * (s %/ 4) = 2 * s) 1:/# E3.
  have Ia : 3 * s * b + 4 * i + r = 3 * s * b + (4 * i + r) by ring.
  have Ib : 3 * s * b + s + 4 * i + r = 3 * s * b + (4 * i + r) + s by ring.
  have Ic : 3 * s * b + 2 * s + 4 * i + r = 3 * s * b + (4 * i + r) + 2 * s by ring.
  rewrite Ia Ib Ic.
  case (t = 0) => T0.
  - by rewrite T0 /= (_ : 3 * s * b + s * 0 + 4 * i + r = 3 * s * b + (4 * i + r)) 1:#ring U0.
  case (t = 1) => T1.
  - by rewrite T1 /= (_ : 3 * s * b + s * 1 + 4 * i + r = 3 * s * b + (4 * i + r) + s) 1:#ring U1.
  have T2 : t = 2 by smt().
  by rewrite T2 /= (_ : 3 * s * b + s * 2 + 4 * i + r = 3 * s * b + (4 * i + r) + 2 * s) 1:#ring U2.
by apply back.
qed.

lemma ps1_comp (a c : int -> int) (t g r rt : int) :
  (t = 0 \/ t = 1) => 0 <= r < 4 => p1rel a c =>
  (rt - (if t = 0 then zdec 1 else 1 - zdec 1)) %% 3457 = 0 =>
  (g ^ 144 - rt) %% 3457 = 0 =>
  component_eval c (576 * t) 144 4 r g %% 3457 = component_eval a 0 (2 * 144) 4 r g %% 3457.
proof.
move=> Ht Hr Hs Hrt Hg.
apply (component_binary_evaluation a c 0 (576 * t) 144 4 rt g r 3457) => //.
+ move=> i Hi.
  have := Hs (4 * i + r) _; first smt().
  rewrite /sfwd => [[Hu Hv]].
  case (t = 0) => T.
  - move: Hrt; rewrite T /= => Hrt.
    rewrite (_ : 0 + 4 * i + r = 4 * i + r) 1:#ring (_ : 0 + 4 * 144 + 4 * i + r = 4 * i + r + 576) 1:#ring Hu.
    by rewrite (pcongr _ _ rt (zdec 1)).
  have T1 : t = 1 by smt().
  move: Hrt; rewrite T1 /= => Hrt.
  rewrite (_ : 576 + 4 * i + r = 4 * i + r + 576) 1:#ring Hv.
  by rewrite (pcongr _ _ rt (1 - zdec 1)).
by apply back.
qed.

lemma psel2 (l : int -> int) (z b t : int) : (t = 0 \/ t = 1) =>
  (l (2 * b) - z) %% 3457 = 0 => (l (2 * b + 1) + z) %% 3457 = 0 =>
  (l (2 * b + t) - (if t = 0 then z else - z)) %% 3457 = 0.
proof. by case=> ->. qed.

lemma psel3 (l : int -> int) (b t : int) : 0 <= t < 3 =>
  (l (3 * b + t) - (if t = 0 then l (3 * b) else if t = 1 then l (3 * b + 1) else l (3 * b + 2))) %% 3457 = 0.
proof. by move=> Ht; case (t = 0) => [->|?]; [|case (t = 1) => [->|?]; [|have -> : t = 2 by smt()]]. qed.

lemma psplit2 (c : int) : c = 2 * (c %/ 2) + c %% 2 /\ (c %% 2 = 0 \/ c %% 2 = 1).
proof. smt(divz_eq modz_ge0 ltz_pmod). qed.

lemma psplit3 (c : int) : c = 3 * (c %/ 3) + c %% 3 /\ 0 <= c %% 3 < 3.
proof. smt(divz_eq modz_ge0 ltz_pmod). qed.

lemma pr2_step (a c : int -> int) (s k0 cnt ch g : int) (l : int -> int) :
  0 < s => s %% 4 = 0 => 0 <= ch < 2 * cnt =>
  p2rel a c s k0 cnt =>
  (forall b, 0 <= b < cnt => (l (2 * b) - zdec (k0 + b)) %% 3457 = 0 /\ (l (2 * b + 1) + zdec (k0 + b)) %% 3457 = 0) =>
  (g ^ (s %/ 4) - l ch) %% 3457 = 0 =>
  forall r, 0 <= r < 4 =>
  component_eval c (s * ch) (s %/ 4) 4 r g %% 3457 =
  component_eval a (2 * s * (ch %/ 2)) (2 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hc Hrel Hroot Hg r Hr.
have [Ec Et] := psplit2 ch.
have Hb : 0 <= ch %/ 2 < cnt by smt(divz_ge0 ltz_divLR).
have [R0 R1] := Hroot (ch %/ 2) Hb.
have S := psel2 l (zdec (k0 + ch %/ 2)) (ch %/ 2) (ch %% 2) Et R0 R1.
rewrite -Ec in S.
have := pr2_comp a c s k0 cnt (ch %/ 2) (ch %% 2) g r (l ch) Hs Hs3 Hb Et Hr Hrel S Hg.
have Ei : 2 * s * (ch %/ 2) + s * (ch %% 2) = s * ch.
+ by rewrite {3}Ec; ring.
by rewrite Ei.
qed.

lemma pr3_step (a c : int -> int) (s k0 cnt ch g : int) (l : int -> int) :
  0 < s => s %% 4 = 0 => 0 <= ch < 3 * cnt =>
  p3rel a c s k0 cnt =>
  (forall b, 0 <= b < cnt => l (3 * b) = zdec (k0 + 2 * b) /\
     (l (3 * b + 1) - 2734 * zdec (k0 + 2 * b)) %% 3457 = 0 /\
     (l (3 * b + 2) - 2734 * 2734 * zdec (k0 + 2 * b)) %% 3457 = 0 /\
     (zdec (k0 + 2 * b + 1) - zdec (k0 + 2 * b) * zdec (k0 + 2 * b)) %% 3457 = 0) =>
  (g ^ (s %/ 4) - l ch) %% 3457 = 0 =>
  forall r, 0 <= r < 4 =>
  component_eval c (s * ch) (s %/ 4) 4 r g %% 3457 =
  component_eval a (3 * s * (ch %/ 3)) (3 * (s %/ 4)) 4 r g %% 3457.
proof.
move=> Hs Hs3 Hc Hrel Hroot Hg r Hr.
have [Ec Et] := psplit3 ch.
have Hb : 0 <= ch %/ 3 < cnt by smt(divz_ge0 ltz_divLR).
have [E0 [E1 [E2 EZ]]] := Hroot (ch %/ 3) Hb.
have := pr3_comp a c s k0 cnt (ch %/ 3) (ch %% 3) g r
  (l (3 * (ch %/ 3))) (l (3 * (ch %/ 3) + 1)) (l (3 * (ch %/ 3) + 2)) Hs Hs3 Hb Et Hr Hrel EZ _ E1 E2 _.
+ by rewrite E0.
+ have S := psel3 l (ch %/ 3) (ch %% 3) Et.
  rewrite -Ec in S.
  pose v := (if ch %% 3 = 0 then l (3 * (ch %/ 3)) else if ch %% 3 = 1 then l (3 * (ch %/ 3) + 1) else l (3 * (ch %/ 3) + 2)).
  have -> : g ^ (s %/ 4) - v = (g ^ (s %/ 4) - l ch) + (l ch - v) by ring.
  by apply add0.
have Ei : 3 * s * (ch %/ 3) + s * (ch %% 3) = s * ch.
+ by rewrite {3}Ec; ring.
by rewrite Ei.
qed.

lemma pdd (k a b : int) : 0 < a => 0 < b => k %/ a %/ b = k %/ (a * b).
proof. by move=> Ha Hb; rewrite -divz_mulp. qed.

op pfwd7 (a v1 v2 v3 v4 v5 v6 v7 : int -> int) =
  p1rel a v1 /\ p3rel v1 v2 192 2 2 /\ p3rel v2 v3 64 6 6 /\
  p2rel v3 v4 32 18 18 /\ p2rel v4 v5 16 36 36 /\ p2rel v5 v6 8 72 72 /\ p2rel v6 v7 4 144 144.

lemma pforward_chain (a v1 v2 v3 v4 v5 v6 v7 : int -> int) (k r : int) :
  pfwd7 a v1 v2 v3 v4 v5 v6 v7 => 0 <= k < 288 => 0 <= r < 4 =>
  v7 (4 * k + r) %% 3457 = component_eval a 0 288 4 r (leaf k) %% 3457.
proof.
move=> Hf Hk Hr.
have R2 : 0 <= k %/ 2 < 144 by smt(divz_ge0 ltz_divLR).
have R4 : 0 <= k %/ 4 < 72 by smt(divz_ge0 ltz_divLR).
have R8 : 0 <= k %/ 8 < 36 by smt(divz_ge0 ltz_divLR).
have R16 : 0 <= k %/ 16 < 18 by smt(divz_ge0 ltz_divLR).
have R48 : 0 <= k %/ 48 < 6 by smt(divz_ge0 ltz_divLR).
have R144 : k %/ 144 = 0 \/ k %/ 144 = 1 by smt(divz_ge0 ltz_divLR).
have [S1 [L1 [L2 [L3 [L4 [L5 L6]]]]]] := Hf.
have [P2 [P4 [P8 [P16 [P48 P144]]]]] := paths k Hk.
have E7 := pr2_step v6 v7 4 144 144 k (leaf k) lev3 _ _ _ L6 r2root3 _ r Hr; 1..3: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 4 %/ 4 = 1) 1:// expr1 /leaf.
have E6 := pr2_step v5 v6 8 72 72 (k %/ 2) (leaf k) lev6 _ _ _ L5 r2root6 _ r Hr; 1..3: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 8 %/ 4 = 2) 1://.
have E5 := pr2_step v4 v5 16 36 36 (k %/ 4) (leaf k) lev12 _ _ _ L4 r2root12 _ r Hr; 1..3: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 16 %/ 4 = 4) 1://.
have E4 := pr2_step v3 v4 32 18 18 (k %/ 8) (leaf k) lev24 _ _ _ L3 r2root24 _ r Hr; 1..3: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 32 %/ 4 = 8) 1://.
have E3 := pr3_step v2 v3 64 6 6 (k %/ 16) (leaf k) lev48 _ _ _ L2 r3root48 _ r Hr; 1..3: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 64 %/ 4 = 16) 1://.
have E2 := pr3_step v1 v2 192 2 2 (k %/ 48) (leaf k) lev144 _ _ _ L1 r3root144 _ r Hr; 1..3: by clear Hf S1 L1 L2 L3 L4 L5 L6; smt().
+ by rewrite (_ : 192 %/ 4 = 48) 1://.
have E1 := ps1_comp a v1 (k %/ 144) (leaf k) r (lev432 (k %/ 144)) R144 Hr S1 _ P144.
+ have [Z0 Z1] := s1root.
  case: R144 => ->; rewrite /=.
  - by rewrite Z0.
  exact Z1.
move: E7 E6 E5 E4 E3 E2 E1.
rewrite (_ : 4 %/ 4 = 1) 1:// (_ : 8 %/ 4 = 2) 1:// (_ : 16 %/ 4 = 4) 1:// (_ : 32 %/ 4 = 8) 1://
        (_ : 64 %/ 4 = 16) 1:// (_ : 192 %/ 4 = 48) 1:// /=.
rewrite !pdd //=.
rewrite component_one => -> -> -> -> -> -> ->.
done.
qed.

(* ---- a constructive virtual forward trace of any coefficient function ---- *)
lemma dm (d q r : int) : 0 < d => 0 <= r < d => (q * d + r) %/ d = q /\ (q * d + r) %% d = r.
proof.
move=> Hd Hr; split.
+ by rewrite divzMDl 1:/# divz_small //; smt().
by rewrite modzMDl modz_small //; smt().
qed.

op vs1 (a : int -> int) (i : int) : int =
  if i < 576 then a i + zdec 1 * a (i + 576) else a (i - 576) + (1 - zdec 1) * a i.

op vt (s k0 : int) (a : int -> int) (i : int) : int =
  let b = i %/ (3 * s) in let o = i %% (3 * s) in let t = o %/ s in let j = o %% s in
  let x0 = a (3 * s * b + j) in let x1 = a (3 * s * b + j + s) in let x2 = a (3 * s * b + j + 2 * s) in
  let z1 = zdec (k0 + 2 * b) in let z2 = zdec (k0 + 2 * b + 1) in
  if t = 0 then x0 + z1 * x1 + z2 * x2
  else if t = 1 then x0 - z2 * x2 + 2734 * (z1 * x1 - z2 * x2)
  else x0 - z1 * x1 - 2734 * (z1 * x1 - z2 * x2).

op vb (s k0 : int) (a : int -> int) = forward_apply 3457 s (fun b => zdec (k0 + b)) a.

lemma vs1_rel (a : int -> int) : p1rel a (vs1 a).
proof.
move=> i Hi; rewrite /sfwd /vs1 /= ifT 1:/# ifF 1:/#.
by [].
qed.

lemma vt_at (s k0 : int) (a : int -> int) (b i t : int) : 0 < s => 0 <= b => 0 <= i < s => 0 <= t < 3 =>
  vt s k0 a (3 * s * b + i + s * t) =
  let x0 = a (3 * s * b + i) in let x1 = a (3 * s * b + i + s) in let x2 = a (3 * s * b + i + 2 * s) in
  let z1 = zdec (k0 + 2 * b) in let z2 = zdec (k0 + 2 * b + 1) in
  if t = 0 then x0 + z1 * x1 + z2 * x2
  else if t = 1 then x0 - z2 * x2 + 2734 * (z1 * x1 - z2 * x2)
  else x0 - z1 * x1 - 2734 * (z1 * x1 - z2 * x2).
proof.
move=> Hs Hb Hi Ht.
have [D1 M1] := dm (3 * s) b (i + s * t) _ _; first 2 smt().
have [D2 M2] := dm s t i _ _; first 2 smt().
rewrite /vt /=.
rewrite (_ : 3 * s * b + i + s * t = b * (3 * s) + (i + s * t)) 1:#ring D1 M1.
by rewrite (_ : i + s * t = t * s + i) 1:#ring D2 M2.
qed.

lemma vt_rel (s k0 cnt : int) (a : int -> int) : 0 < s => p3rel a (vt s k0 a) s k0 cnt.
proof.
move=> Hs b i Hb Hi.
have V0 := vt_at s k0 a b i 0 Hs _ Hi _; first 2 smt().
have V1 := vt_at s k0 a b i 1 Hs _ Hi _; first 2 smt().
have V2 := vt_at s k0 a b i 2 Hs _ Hi _; first 2 smt().
move: V0 V1 V2 => /=.
rewrite (_ : 3 * s * b + i + s = 3 * s * b + i + s * 1) 1:#ring.
rewrite (_ : 3 * s * b + i + 2 * s = 3 * s * b + i + s * 2) 1:#ring.
move=> -> -> ->.
by rewrite /tfwd.
qed.

lemma vb_rel (s k0 cnt : int) (a : int -> int) : 0 < s => p2rel a (vb s k0 a) s k0 cnt.
proof. by move=> Hs; rewrite /p2rel /vb; apply forward_apply_stage. qed.

op [opaque] tr1 (a : int -> int) = vs1 a.
op [opaque] tr2 (a : int -> int) = vt 192 2 (tr1 a).
op [opaque] tr3 (a : int -> int) = vt 64 6 (tr2 a).
op [opaque] tr4 (a : int -> int) = vb 32 18 (tr3 a).
op [opaque] tr5 (a : int -> int) = vb 16 36 (tr4 a).
op [opaque] tr6 (a : int -> int) = vb 8 72 (tr5 a).
op [opaque] tr7 (a : int -> int) = vb 4 144 (tr6 a).

lemma tr1E (a : int -> int) : tr1 a = vs1 a by rewrite /tr1.
lemma tr2E (a : int -> int) : tr2 a = vt 192 2 (tr1 a) by rewrite /tr2.
lemma tr3E (a : int -> int) : tr3 a = vt 64 6 (tr2 a) by rewrite /tr3.
lemma tr4E (a : int -> int) : tr4 a = vb 32 18 (tr3 a) by rewrite /tr4.
lemma tr5E (a : int -> int) : tr5 a = vb 16 36 (tr4 a) by rewrite /tr5.
lemma tr6E (a : int -> int) : tr6 a = vb 8 72 (tr5 a) by rewrite /tr6.
lemma tr7E (a : int -> int) : tr7 a = vb 4 144 (tr6 a) by rewrite /tr7.

lemma trace_rel (a : int -> int) : pfwd7 a (tr1 a) (tr2 a) (tr3 a) (tr4 a) (tr5 a) (tr6 a) (tr7 a).
proof.
rewrite /pfwd7 tr7E tr6E tr5E tr4E tr3E tr2E tr1E.
split; first exact (vs1_rel a).
split; first by apply vt_rel.
split; first by apply vt_rel.
split; first by apply vb_rel.
split; first by apply vb_rel.
split; first by apply vb_rel.
by apply vb_rel.
qed.

lemma trace_residue (a : int -> int) (k r : int) : 0 <= k < 288 => 0 <= r < 4 =>
  tr7 a (4 * k + r) %% 3457 = component_eval a 0 288 4 r (leaf k) %% 3457.
proof. by move=> Hk Hr; apply (pforward_chain a (tr1 a) (tr2 a) (tr3 a) (tr4 a) (tr5 a) (tr6 a) (tr7 a) k r (trace_rel a) Hk Hr). qed.
