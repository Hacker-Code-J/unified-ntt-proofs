require import AllCore IntDiv Ring.

(* Local algebra for generated split certificates.  R is the standard
   commutative-ring interface: concrete clones must realize its ring laws.
   These identities also apply to polynomial rings, but do not by themselves
   assert coprimality, a CRT isomorphism, array layout, or program correctness.
   Root and inverse conditions are explicit premises, never correctness axioms. *)
abstract theory SplitRing.
clone import Ring.ComRing as R.

lemma initial_factor_residual (x z : t) :
  (x - z) * (x - (oner - z)) =
    x * x - x + oner - (z * z - z + oner).
proof. ring. qed.

lemma initial_factor (x z : t) :
  z * z - z + oner = zeror =>
  x * x - x + oner = (x - z) * (x - (oner - z)).
proof. move=> Hz; rewrite initial_factor_residual Hz subr0; done. qed.

lemma radix2_factor (x z : t) :
  x * x - z * z = (x - z) * (x + z).
proof. ring. qed.

lemma radix3_factor (x z w : t) :
  w * w + w + oner = zeror =>
  x * x * x - z * z * z =
    (x - z) * (x - z * w) * (x - z * (w * w)).
proof. move=> Hw; ring Hw. qed.

(* Remainder identities provide witnesses for divisibility by each child
   binomial.  In a polynomial-ring clone, a,b,c may themselves be blocks. *)
lemma linear_remainder (a b x r : t) :
  a + x * b = (x - r) * b + (a + r * b).
proof. ring. qed.

lemma quadratic_remainder (a b c x r : t) :
  a + x * b + x * x * c =
    (x - r) * (b + (x + r) * c) + (a + r * b + r * r * c).
proof. ring. qed.

op initial_butterfly (a b z : t) : t * t =
  (a + z * b, a + b - z * b).

lemma initial_butterfly_low (a b z : t) :
  (initial_butterfly a b z).`1 = a + z * b.
proof. by rewrite /initial_butterfly. qed.

lemma initial_butterfly_high (a b z : t) :
  (initial_butterfly a b z).`2 = a + (oner - z) * b.
proof. rewrite /initial_butterfly /=; ring. qed.

lemma initial_remainders (a b x z : t) :
  a + x * b = (x - z) * b + (initial_butterfly a b z).`1 /\
  a + x * b =
    (x - (oner - z)) * b + (initial_butterfly a b z).`2.
proof. rewrite /initial_butterfly /=; split; ring. qed.

lemma initial_recombine (a b z iz : t) :
  (z + z - oner) * iz = oner =>
  let uv = initial_butterfly a b z in
  iz * (z * uv.`2 - (oner - z) * uv.`1) = a /\
  iz * (uv.`1 - uv.`2) = b.
proof. move=> Hiz; rewrite /initial_butterfly /=; split; ring Hiz. qed.

op radix2_butterfly (a b z : t) : t * t =
  (a + z * b, a - z * b).

lemma radix2_remainders (a b x z : t) :
  a + x * b = (x - z) * b + (radix2_butterfly a b z).`1 /\
  a + x * b = (x + z) * b + (radix2_butterfly a b z).`2.
proof. rewrite /radix2_butterfly /=; split; ring. qed.

lemma radix2_recombine (a b z i2 iz : t) :
  (oner + oner) * i2 = oner => z * iz = oner =>
  let uv = radix2_butterfly a b z in
  i2 * (uv.`1 + uv.`2) = a /\ i2 * iz * (uv.`1 - uv.`2) = b.
proof. move=> Hi2 Hiz; rewrite /radix2_butterfly /=; split; ring Hi2 Hiz. qed.

op radix3_butterfly (a b c z w : t) : t * t * t =
  (a + z * b + z * z * c,
   a + z * w * b + z * z * w * w * c,
   a + z * w * w * b + z * z * w * c).

lemma radix3_remainders (a b c x z w : t) :
  w * w + w + oner = zeror =>
  let uvw = radix3_butterfly a b c z w in
  a + x * b + x * x * c =
    (x - z) * (b + (x + z) * c) + uvw.`1 /\
  a + x * b + x * x * c =
    (x - z * w) * (b + (x + z * w) * c) + uvw.`2 /\
  a + x * b + x * x * c =
    (x - z * w * w) * (b + (x + z * w * w) * c) + uvw.`3.
proof.
  move=> Hw; rewrite /radix3_butterfly /=.
  split; first by ring Hw.
  split; ring Hw.
qed.

lemma radix3_recombine (a b c z w i3 iz : t) :
  w * w + w + oner = zeror =>
  (oner + oner + oner) * i3 = oner => z * iz = oner =>
  let uvw = radix3_butterfly a b c z w in
  i3 * (uvw.`1 + uvw.`2 + uvw.`3) = a /\
  i3 * iz * (uvw.`1 + w * w * uvw.`2 + w * uvw.`3) = b /\
  i3 * iz * iz * (uvw.`1 + w * uvw.`2 + w * w * uvw.`3) = c.
proof.
  move=> Hw Hi3 Hiz; rewrite /radix3_butterfly /=.
  split; first by ring Hw Hi3 Hiz.
  split; ring Hw Hi3 Hiz.
qed.

end SplitRing.
