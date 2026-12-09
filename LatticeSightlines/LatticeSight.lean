/-
Part of lean-lattice-sightlines (https://github.com/metavert-io/lean-lattice-sightlines).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-lattice-sightlines (2026), https://github.com/metavert-io/lean-lattice-sightlines.
-/
import Mathlib

/-!
# Lattice sight lines: rays of rational slope against disks at lattice points

Written for MathOverflow question 483584 (Joseph O'Rourke: Pólya's orchard with trees at the Gaussian
primes); a companion to `Visibility.lean`. Orchard problems ask
whether the disks of radius `r` at some set of lattice points (all of them, the primes, the Gaussian
primes, ...) block every ray from the origin. By symmetry one usually looks at slopes `t ∈ [0, 1]`
(direction `(1, t)`) and trees in the octant `0 ≤ b ≤ a`. The closed disk of squared radius `c` at
`(a, b)` meets the line of slope `t` exactly when `(a t - b)^2 ≤ c (1 + t^2)`.

* `piece`: for `c ≤ a^2` that inequality is a convex quadratic in `t`, so a tree that blocks the
  slopes `s` and `e` blocks every slope between them. Covers of `[0, 1]` by finitely many trees
  with rational breakpoints are therefore checked at the breakpoints only.
* `blocks_div_iff`: at a rational slope `p / q` the condition is `(a p - b q)^2 ≤ c (q^2 + p^2)`.
* `escape_of_ne`: a lattice point off the line of slope `p / q` is at squared distance at least
  `1 / (p^2 + q^2)` from it, so disks with `r^2 < 1 / (p^2 + q^2)` cannot block that ray unless a
  tree sits on the line. `not_prime_norm_mul`: the lattice points `k (q, p)` on that line have norm
  `k^2 (q^2 + p^2)`, never prime when `q^2 + p^2` is not prime. Together: the ray of slope `1/3`
  escapes every Gaussian-prime orchard with `r < 1/√10` (section 5).
* `octant_le`: the octant representative `(max |x| |y|, min |x| |y|)` of a point is at least as
  close to every line of slope `t ∈ [0, 1]` as the point itself (the usual symmetry reduction).
* `Piece`, `coverOK`, `coverOK_sound`, `slopesBlocked_of_coverOK`: a slope-cover certificate made of
  natural numbers, checked by `decide` in integer arithmetic, whose soundness gives every slope in
  `[0, 1]` a blocking tree from the list. Certificates can be found by a short search over trees and
  breakpoints (`examples/find_cover.py` is one), and the kernel only has to check them.
* `SlopesBlocked T N c`: every slope in `[0, 1]` meets a tree of the orchard `T` of norm at most `N`;
  `le_of_slopesBlocked` turns one escaping slope into a lower bound for the squared radius.
* Section 5, worked example: the Gaussian-prime orchard is blocked at squared radius `1/10` by the trees of
  norm at most `101` (`gauss_blocked_101`), and never below `1/10` (`gauss_escape_third`).
-/

namespace LatticeSight

/-! ## 1. One tree, one interval of slopes -/

/-- Convexity in the slope: for `c ≤ a²`, a tree that blocks the slopes `s` and `e` blocks every slope
between them. -/
lemma piece {a b c s e t : ℝ} (hc : c ≤ a ^ 2) (hs : (a * s - b) ^ 2 ≤ c * (1 + s ^ 2))
    (he : (a * e - b) ^ 2 ≤ c * (1 + e ^ 2)) (h1 : s ≤ t) (h2 : t ≤ e) :
    (a * t - b) ^ 2 ≤ c * (1 + t ^ 2) := by
  have key : (e - s) * ((a * t - b) ^ 2 - c * (1 + t ^ 2)) =
      (e - t) * ((a * s - b) ^ 2 - c * (1 + s ^ 2)) + (t - s) * ((a * e - b) ^ 2 - c * (1 + e ^ 2))
        - (a ^ 2 - c) * (t - s) * (e - t) * (e - s) := by ring
  have h3 : (e - t) * ((a * s - b) ^ 2 - c * (1 + s ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h4 : (t - s) * ((a * e - b) ^ 2 - c * (1 + e ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h5 : 0 ≤ (a ^ 2 - c) * (t - s) * (e - t) * (e - s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have hts : t = s := le_antisymm (by linarith) h1
    rw [hts]
    exact hs
  · by_contra hX
    replace hX := not_le.mp hX
    have : 0 < (e - s) * ((a * t - b) ^ 2 - c * (1 + t ^ 2)) := mul_pos (by linarith) (by linarith)
    linarith

/-- At a rational slope `p / q` blocking is a polynomial inequality without denominators. -/
lemma blocks_div_iff {a b c p q : ℝ} (hq : 0 < q) :
    (a * (p / q) - b) ^ 2 ≤ c * (1 + (p / q) ^ 2) ↔ (a * p - b * q) ^ 2 ≤ c * (q ^ 2 + p ^ 2) := by
  have hq0 : q ≠ 0 := hq.ne'
  have e1 : (a * (p / q) - b) ^ 2 = (a * p - b * q) ^ 2 / q ^ 2 := by field_simp
  have e2 : c * (1 + (p / q) ^ 2) = c * (q ^ 2 + p ^ 2) / q ^ 2 := by field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]

/-! ## 2. Escaping rays -/

/-- A lattice point off the line of slope `p / q` (`a p ≠ b q`) is at squared distance at least
`1 / (q^2 + p^2)` from it: below that squared radius its disk misses the ray. -/
lemma escape_of_ne {a b : ℤ} {p q : ℕ} (hq : 0 < q) (hne : a * p ≠ b * q) {c : ℝ}
    (hc : c < 1 / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2)) :
    c * (1 + ((p : ℝ) / q) ^ 2) < ((a : ℝ) * (p / q) - b) ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ 2 + (p : ℝ) ^ 2 := by positivity
  have hint : (1 : ℤ) ≤ (a * p - b * q) ^ 2 := by
    have h0 : a * p - b * q ≠ 0 := sub_ne_zero.mpr hne
    have : 0 < (a * p - b * q) ^ 2 := by positivity
    omega
  have hreal : (1 : ℝ) ≤ ((a : ℝ) * p - b * q) ^ 2 := by exact_mod_cast hint
  have hc' : c * ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) < 1 := by
    rwa [lt_div_iff₀ hpos] at hc
  by_contra hle
  replace hle := not_lt.mp hle
  rw [blocks_div_iff hq'] at hle
  linarith

/-- The boundary case of `escape_of_ne`: a lattice point off the line of slope `p / q` is at squared
distance at least `1 / (q^2 + p^2)` from it (equality for the nearest ones). -/
lemma escape_le_of_ne {a b : ℤ} {p q : ℕ} (hq : 0 < q) (hne : a * p ≠ b * q) :
    1 / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) * (1 + ((p : ℝ) / q) ^ 2) ≤ ((a : ℝ) * (p / q) - b) ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ 2 + (p : ℝ) ^ 2 := by positivity
  have hint : (1 : ℤ) ≤ (a * p - b * q) ^ 2 := by
    have h0 : a * p - b * q ≠ 0 := sub_ne_zero.mpr hne
    have : 0 < (a * p - b * q) ^ 2 := by positivity
    omega
  have hreal : (1 : ℝ) ≤ ((a : ℝ) * p - b * q) ^ 2 := by exact_mod_cast hint
  have e1 : ((a : ℝ) * (p / q) - b) ^ 2 = ((a : ℝ) * p - b * q) ^ 2 / (q : ℝ) ^ 2 := by
    field_simp
  have e2 : 1 / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) * (1 + ((p : ℝ) / q) ^ 2) = 1 / (q : ℝ) ^ 2 := by
    field_simp
  rw [e1, e2]
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr hreal

/-- The lattice points `k (q, p)` on the line of slope `p / q` have norm `k^2 (q^2 + p^2)`: never
prime when `q^2 + p^2` is not prime. -/
lemma not_prime_norm_mul {p q k : ℕ} (h : ¬ Nat.Prime (q ^ 2 + p ^ 2)) :
    ¬ Nat.Prime ((k * q) ^ 2 + (k * p) ^ 2) := by
  intro hp
  have hfac : (k * q) ^ 2 + (k * p) ^ 2 = k ^ 2 * (q ^ 2 + p ^ 2) := by ring
  rw [hfac] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨hk, _⟩ | ⟨hqp, _⟩
  · exact Nat.Prime.not_prime_pow (le_refl 2) hk
  · exact h hqp

/-! ## 3. The octant reduction -/

/-- The octant representative `(max |x| |y|, min |x| |y|)` of a point is at least as close to every
line of slope `t ∈ [0, 1]` through the origin as the point itself: `(x t - y)^2 / (1 + t^2)` is the
squared distance, and the representative maximizes `x + y t` among the eight signed permutations. -/
lemma octant_le {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (max |x| |y| * t - min |x| |y|) ^ 2 ≤ (x * t - y) ^ 2 := by
  have hx := sq_abs x
  have hy := sq_abs y
  have hsum : |x + y * t| ≤ |x| + |y| * t := by
    calc |x + y * t| ≤ |x| + |y * t| := abs_add_le _ _
      _ = |x| + |y| * t := by rw [abs_mul, abs_of_nonneg ht0]
  have hxa := abs_nonneg x
  have hya := abs_nonneg y
  have key : ∀ u v : ℝ, (u * t - v) ^ 2 = (u ^ 2 + v ^ 2) * (1 + t ^ 2) - (u + v * t) ^ 2 := by
    intro u v; ring
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h, min_eq_left h]
    have hb : |x + y * t| ≤ |y| + |x| * t := by nlinarith
    have hsq : (x + y * t) ^ 2 ≤ (|y| + |x| * t) ^ 2 := by
      rw [← sq_abs (x + y * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [key, key x y]
    nlinarith
  · rw [max_eq_left h, min_eq_right h]
    have hsq : (x + y * t) ^ 2 ≤ (|x| + |y| * t) ^ 2 := by
      rw [← sq_abs (x + y * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [key, key x y]
    nlinarith

/-! ## 4. Slope-cover certificates checked by `decide` -/

/-- One piece of a slope cover: the octant tree `(a, b)` blocks every slope from the previous
breakpoint up to `p / q`. -/
structure Piece where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ

/-- The tree `(a, b)` blocks the slope `p / q` at squared radius `cn / cd` (cleared of denominators). -/
def okAt (cn cd a b p q : ℕ) : Bool :=
  decide ((cd : ℤ) * ((a : ℤ) * p - (b : ℤ) * q) ^ 2 ≤ (cn : ℤ) * ((q : ℤ) ^ 2 + (p : ℤ) ^ 2))

/-- A piece starting at `p₀ / q₀`: positive denominator, convexity (`c ≤ a^2`), and blocking at both ends. -/
def pieceOK (cn cd p₀ q₀ : ℕ) (x : Piece) : Bool :=
  decide (0 < x.q) && decide (cn ≤ cd * x.a ^ 2) && okAt cn cd x.a x.b p₀ q₀ && okAt cn cd x.a x.b x.p x.q

/-- The list covers the slopes from `p₀ / q₀` to `1`: consecutive pieces share breakpoints and the last
one ends at or beyond `1`. -/
def coverOK (cn cd : ℕ) : ℕ → ℕ → List Piece → Bool
  | _, _, [] => false
  | p₀, q₀, [x] => pieceOK cn cd p₀ q₀ x && decide (x.q ≤ x.p)
  | p₀, q₀, x :: y :: L => pieceOK cn cd p₀ q₀ x && coverOK cn cd x.p x.q (y :: L)

/-- Soundness of `okAt`: if it answers `true`, the tree `(a, b)` blocks the slope `p / q` at squared radius
`cn / cd`, as an inequality between real numbers. -/
lemma okAt_real {cn cd a b p q : ℕ} (hcd : 0 < cd) (hq : 0 < q) (h : okAt cn cd a b p q = true) :
    ((a : ℝ) * ((p : ℝ) / q) - b) ^ 2 ≤ (cn : ℝ) / cd * (1 + ((p : ℝ) / q) ^ 2) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  rw [blocks_div_iff hq']
  have hz : (cd : ℤ) * ((a : ℤ) * p - (b : ℤ) * q) ^ 2 ≤ (cn : ℤ) * ((q : ℤ) ^ 2 + (p : ℤ) ^ 2) := by
    simpa [okAt] using h
  have hr : (cd : ℝ) * ((a : ℝ) * p - (b : ℝ) * q) ^ 2 ≤ (cn : ℝ) * ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
    exact_mod_cast hz
  rw [div_mul_eq_mul_div, le_div_iff₀ hcd']
  linarith

/-- Soundness of `pieceOK`: the tree of the piece blocks every slope from `p₀ / q₀` up to the piece's
breakpoint `x.p / x.q` (by convexity, `piece`). -/
lemma pieceOK_spec {cn cd p₀ q₀ : ℕ} (hcd : 0 < cd) (hq₀ : 0 < q₀) {x : Piece}
    (h : pieceOK cn cd p₀ q₀ x = true) :
    0 < x.q ∧ ∀ t : ℝ, (p₀ : ℝ) / q₀ ≤ t → t ≤ (x.p : ℝ) / x.q →
      ((x.a : ℝ) * t - x.b) ^ 2 ≤ (cn : ℝ) / cd * (1 + t ^ 2) := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hconv⟩, hs⟩, he⟩ := h
  refine ⟨hq, fun t h1 h2 => ?_⟩
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  have hc : (cn : ℝ) / cd ≤ (x.a : ℝ) ^ 2 := by
    rw [div_le_iff₀ hcd']
    have : (cn : ℝ) ≤ cd * (x.a : ℝ) ^ 2 := by exact_mod_cast hconv
    linarith
  exact piece hc (okAt_real hcd hq₀ hs) (okAt_real hcd hq he) h1 h2

/-- **Soundness of slope-cover certificates.** If `coverOK cn cd p₀ q₀ L = true`, with `cd > 0` and
`q₀ > 0`, then every slope `t` with `p₀ / q₀ ≤ t ≤ 1` is blocked by some tree of the list `L`: the closed
disk of squared radius `cn / cd` at `(x.a, x.b)` meets the line of slope `t`. -/
theorem coverOK_sound {cn cd : ℕ} (hcd : 0 < cd) :
    ∀ (L : List Piece) (p₀ q₀ : ℕ), 0 < q₀ → coverOK cn cd p₀ q₀ L = true →
      ∀ t : ℝ, (p₀ : ℝ) / q₀ ≤ t → t ≤ 1 →
        ∃ x ∈ L, ((x.a : ℝ) * t - x.b) ^ 2 ≤ (cn : ℝ) / cd * (1 + t ^ 2)
  | [], _, _, _, h, _, _, _ => by simp [coverOK] at h
  | [x], p₀, q₀, hq₀, h, t, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hx, hend⟩ := h
    obtain ⟨hq, hpc⟩ := pieceOK_spec hcd hq₀ hx
    have hq' : (0 : ℝ) < x.q := by exact_mod_cast hq
    have h1' : (1 : ℝ) ≤ (x.p : ℝ) / x.q := by
      rw [le_div_iff₀ hq', one_mul]
      exact_mod_cast hend
    exact ⟨x, by simp, hpc t h1 (h2.trans h1')⟩
  | x :: y :: L, p₀, q₀, hq₀, h, t, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true] at h
    obtain ⟨hx, hrest⟩ := h
    obtain ⟨hq, hpc⟩ := pieceOK_spec hcd hq₀ hx
    rcases le_total t ((x.p : ℝ) / x.q) with ht | ht
    · exact ⟨x, by simp, hpc t h1 ht⟩
    · obtain ⟨z, hz, hzt⟩ := coverOK_sound hcd (y :: L) x.p x.q hq hrest t ht h2
      exact ⟨z, List.mem_cons.mpr (Or.inr hz), hzt⟩

/-- Every slope in `[0, 1]` is blocked, at squared radius `c`, by a tree of `T` (octant coordinates)
of norm at most `N`. The orchard `T` should not contain the observer's own point `(0, 0)`, which would
block every slope. -/
def SlopesBlocked (T : ℕ → ℕ → Prop) (N c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ a b : ℕ, T a b ∧ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ N ∧
    ((a : ℝ) * t - b) ^ 2 ≤ c * (1 + t ^ 2)

/-- Blocking survives a larger norm bound `N'` and a larger squared radius `c'`. -/
lemma SlopesBlocked.mono {T : ℕ → ℕ → Prop} {N N' c c' : ℝ} (h : SlopesBlocked T N c) (hN : N ≤ N')
    (hc : c ≤ c') : SlopesBlocked T N' c' := by
  intro t h0 h1
  obtain ⟨a, b, ht, hn, hq⟩ := h t h0 h1
  exact ⟨a, b, ht, hn.trans hN, hq.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- A checked certificate whose trees all lie in `T` within norm `N` blocks every slope. -/
theorem slopesBlocked_of_coverOK {T : ℕ → ℕ → Prop} {N : ℝ} {cn cd : ℕ} (hcd : 0 < cd)
    {L : List Piece} (h : coverOK cn cd 0 1 L = true)
    (hT : ∀ x ∈ L, T x.a x.b ∧ (x.a : ℝ) ^ 2 + (x.b : ℝ) ^ 2 ≤ N) :
    SlopesBlocked T N ((cn : ℝ) / cd) := by
  intro t h0 h1
  obtain ⟨x, hx, hxt⟩ := coverOK_sound hcd L 0 1 one_pos h t (by simpa using h0) h1
  exact ⟨x.a, x.b, (hT x hx).1, (hT x hx).2, hxt⟩

/-- An escaping slope: if every tree of `T` within norm `N` misses the slope `t` at squared radius `c`,
then blocking needs squared radius at least `c`. -/
lemma le_of_slopesBlocked {T : ℕ → ℕ → Prop} {N r2 c t : ℝ} (h : SlopesBlocked T N r2) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (hesc : ∀ a b : ℕ, T a b → (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ N →
      c * (1 + t ^ 2) ≤ ((a : ℝ) * t - b) ^ 2) : c ≤ r2 := by
  obtain ⟨a, b, ht, hn, hq⟩ := h t h0 h1
  exact le_of_mul_le_mul_right ((hesc a b ht hn).trans hq) (by positivity)

/-! ## 5. Worked example: the Gaussian-prime orchard (MathOverflow question 483584)

The predicate `GaussTree` and the critical radii below follow the formal statement of that question on
Left to Solve, written by another contributor (Apache License 2.0; see `NOTICE`). -/

/-- Octant Gaussian primes: prime norm, or an axis prime `≡ 3 mod 4`. -/
def GaussTree (a b : ℕ) : Prop := b ≤ a ∧ (Nat.Prime (a ^ 2 + b ^ 2) ∨ (b = 0 ∧ Nat.Prime a ∧ a % 4 = 3))

/-- The cover for `R^2 ≥ 101` at `r^2 = 1/10`, checked by `decide`. -/
lemma gauss_cover_101 : coverOK 1 10 0 1
    [⟨3, 0, 1, 10⟩, ⟨10, 1, 1, 8⟩, ⟨6, 1, 1, 5⟩, ⟨4, 1, 1, 3⟩, ⟨2, 1, 2, 3⟩, ⟨1, 1, 1, 1⟩] = true := by
  decide

/-- The other four covers (`r^2 = 1, 9/26, 9/50, 9/82` with trees of norm at most
`2, 9, 17, 37`), also checked by `decide`. -/
lemma gauss_covers_small :
    coverOK 1 1 0 1 [⟨1, 1, 1, 1⟩] = true ∧
    coverOK 9 26 0 1 [⟨3, 0, 1, 5⟩, ⟨2, 1, 1, 2⟩, ⟨1, 1, 1, 1⟩] = true ∧
    coverOK 9 50 0 1 [⟨3, 0, 1, 7⟩, ⟨4, 1, 1, 3⟩, ⟨2, 1, 2, 3⟩, ⟨1, 1, 1, 1⟩] = true ∧
    coverOK 9 82 0 1 [⟨3, 0, 1, 9⟩, ⟨6, 1, 1, 5⟩, ⟨4, 1, 1, 3⟩, ⟨2, 1, 2, 3⟩, ⟨1, 1, 1, 1⟩] = true := by
  decide

/-- A wrong certificate is rejected: at `r^2 = 9/27 < 9/26` the slope `1/5` escapes. -/
lemma gauss_cover_rejects : coverOK 9 27 0 1 [⟨3, 0, 1, 5⟩, ⟨2, 1, 1, 2⟩, ⟨1, 1, 1, 1⟩] = false := by
  decide

/-- **The Gaussian-prime orchard is blocked at squared radius `1/10`.** Every slope in `[0, 1]` meets a
tree of squared radius `1/10` at a Gaussian prime of norm at most `101` (certificate `gauss_cover_101`). -/
lemma gauss_blocked_101 : SlopesBlocked GaussTree 101 (1 / 10) := by
  have h := slopesBlocked_of_coverOK (T := GaussTree) (N := 101) (by norm_num) gauss_cover_101 ?_
  · simpa using h
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [GaussTree]

/-- The ray of slope `1/3` meets no Gaussian prime (`a = 3 b` has norm `10 b^2`), so no Gaussian-prime
orchard, however large, is blocked with `r^2 < 1/10`. -/
lemma gauss_escape_third {N r2 : ℝ} (h : SlopesBlocked GaussTree N r2) : 1 / 10 ≤ r2 := by
  refine le_of_slopesBlocked h (t := 1 / 3) (by norm_num) (by norm_num) ?_
  intro a b ht _
  have hne : (a : ℤ) * ((1 : ℕ) : ℤ) ≠ (b : ℤ) * ((3 : ℕ) : ℤ) := by
    push_cast
    intro he
    have hab : a = 3 * b := by omega
    subst hab
    obtain ⟨_, hp | ⟨rfl, hp, _⟩⟩ := ht
    · apply not_prime_norm_mul (p := 1) (q := 3) (k := b) (by norm_num)
      have e : (b * 3) ^ 2 + (b * 1) ^ 2 = (3 * b) ^ 2 + b ^ 2 := by ring
      rw [e]
      exact hp
    · norm_num at hp
  have key := escape_le_of_ne (a := (a : ℤ)) (b := (b : ℤ)) (p := 1) (q := 3) (by norm_num) hne
  push_cast at key
  norm_num at key ⊢
  linarith

end LatticeSight
