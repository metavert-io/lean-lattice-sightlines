/-
Part of lean-lattice-sightlines (https://github.com/metavert-io/lean-lattice-sightlines).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-lattice-sightlines (2026), https://github.com/metavert-io/lean-lattice-sightlines.
-/
import LatticeSightlines

/-!
# Worked examples

Longer examples than `examples/Quickstart.lean`, one section per library. `docs/examples.md` explains
them step by step. Build with `lake build`, or check this file alone with
`lake env lean examples/WorkedExamples.lean`.

1. Pólya's orchard with trees of radius `1/10` (`Visibility`).
2. Slope-cover certificates for orchards of your own (`LatticeSight`): Pólya's orchard at radius `1/10`,
   a certificate that is rejected, and an orchard whose critical squared radius is exactly `1`.
3. The three gaps of `n √2` for the interval `[0, 1/3]` are `2`, `3` and `5` (`ThreeGap`).
-/

namespace WorkedExamples

open Real

/-! ## 1. Pólya's orchard with trees of radius `1/10` (`Visibility`)

The trees are the open disks of radius `r = 1/10` around the nonzero lattice points of `ℂ`, and the
observer stands at the origin. -/

/-- Every ray from the origin passes within `1/30` of a nonzero lattice point whose coordinate along the
ray lies in `(0, 110]` (`polya_point` with `r = 1/10`). -/
example (φ : ℝ) :
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ 0 < (m : ℝ) * cos φ + n * sin φ ∧
      (m : ℝ) * cos φ + n * sin φ ≤ 110 ∧ |-(m : ℝ) * sin φ + n * cos φ| ≤ 1 / 30 := by
  have h := Visibility.polya_point (r := 1 / 10) (by norm_num) (by norm_num) φ
  have e1 : (11 : ℝ) / (1 / 10) = 110 := by norm_num
  have e2 : (1 / 10 : ℝ) / 3 = 1 / 30 := by norm_num
  rwa [e1, e2] at h

/-- A nearly straight arc, of curvature at most `(1/10)³ / 500`, enters a tree before arc length `55π`
(`polya_point` finds the lattice point, `arc_hits` shows that the arc passes close to it). -/
example (φ κ : ℝ) (hκ : |κ| ≤ (1 / 10 : ℝ) ^ 3 / 500) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 55 * π ∧ Visibility.InTree (1 / 10) (Visibility.arcPoint φ κ t) := by
  obtain ⟨m, n, hmn, hs, hsL, hw⟩ :=
    Visibility.polya_point (r := 1 / 10) (by norm_num) (by norm_num) φ
  obtain ⟨t, ht0, htL, hd⟩ := Visibility.arc_hits (by norm_num) (by norm_num) hκ hs hsL hw
  refine ⟨t, ht0, ?_, m, n, hmn, hd⟩
  have e : π / 2 * (11 / (1 / 10 : ℝ)) = 55 * π := by ring
  linarith

/-- Along straight lines and circular arcs, nothing farther than `10⁶` from the origin is visible
(`visible_norm_le` with `r = 1/10`). -/
example (z : ℂ) (hz : Visibility.IsVisible (1 / 10) z) : ‖z‖ ≤ 1000000 :=
  calc ‖z‖ ≤ 1000 / (1 / 10) ^ 3 := Visibility.visible_norm_le (by norm_num) (by norm_num) hz
    _ = 1000000 := by norm_num

/-- The same bound in big-O form: `B r ≤ C / r ^ k` for all `0 < r ≤ 1/2` (with `C = 1000`, `k = 3`). -/
example : ∃ (C : ℝ) (k : ℕ), ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → Visibility.B r ≤ ENNReal.ofReal (C / r ^ k) :=
  Visibility.final

/-! ## 2. Slope-cover certificates for orchards of your own (`LatticeSight`)

`LatticeSight` works in octant coordinates: trees are closed disks of squared radius `c` at points `(a, b)`
with `0 ≤ b ≤ a`, and lines of sight have slopes `t ∈ [0, 1]`. An orchard is any predicate
`T : ℕ → ℕ → Prop` on such points; it should not contain the observer's own point `(0, 0)`. -/

/-- Pólya's orchard in octant coordinates: every nonzero lattice point `(a, b)` with `0 ≤ b ≤ a`. -/
def AllTree (a b : ℕ) : Prop := b ≤ a ∧ 0 < a

/-- A slope cover printed by `python3 examples/find_cover.py 1 100 200 --maxden 40`: each piece
`⟨a, b, p, q⟩` says that the tree at `(a, b)` blocks the slopes from the previous breakpoint up to `p / q`. -/
def allCert : List LatticeSight.Piece :=
  [⟨1, 0, 1, 10⟩, ⟨9, 1, 4, 33⟩, ⟨8, 1, 3, 22⟩, ⟨7, 1, 5, 32⟩, ⟨6, 1, 2, 11⟩, ⟨5, 1, 7, 32⟩,
    ⟨9, 2, 7, 30⟩, ⟨4, 1, 8, 29⟩, ⟨7, 2, 3, 10⟩, ⟨3, 1, 7, 19⟩, ⟨8, 3, 12, 31⟩, ⟨5, 2, 8, 19⟩,
    ⟨7, 3, 15, 34⟩, ⟨9, 4, 5, 11⟩, ⟨2, 1, 5, 9⟩, ⟨7, 4, 17, 29⟩, ⟨5, 3, 23, 37⟩, ⟨8, 5, 23, 36⟩,
    ⟨3, 2, 12, 17⟩, ⟨7, 5, 19, 26⟩, ⟨4, 3, 25, 32⟩, ⟨5, 4, 33, 40⟩, ⟨6, 5, 29, 34⟩, ⟨7, 6, 7, 8⟩,
    ⟨1, 1, 1, 1⟩]

/-- The kernel checks the certificate at squared radius `1/100` by evaluation. -/
lemma allCert_ok : LatticeSight.coverOK 1 100 0 1 allCert = true := by
  decide

/-- The same trees do not block at the smaller squared radius `1/101`: the check answers `false`. -/
lemma allCert_rejected : LatticeSight.coverOK 1 101 0 1 allCert = false := by
  decide

/-- **Pólya's orchard at radius `1/10`.** Trees of radius `1/10` at the lattice points of norm at most `97`
(distance at most `√97 < 10` from the origin) block every line of sight with slope in `[0, 1]`. -/
theorem all_blocked_97 : LatticeSight.SlopesBlocked AllTree 97 (1 / 100) := by
  have h := LatticeSight.slopesBlocked_of_coverOK (T := AllTree) (N := 97) (by norm_num) allCert_ok ?_
  · simpa using h
  · intro x hx
    -- the trees of the certificate lie in the orchard and within norm 97: a finite check
    have hall : ∀ y ∈ allCert, y.b ≤ y.a ∧ 0 < y.a ∧ y.a ^ 2 + y.b ^ 2 ≤ 97 := by decide
    obtain ⟨h1, h2, h3⟩ := hall x hx
    exact ⟨⟨h1, h2⟩, by exact_mod_cast h3⟩

/-- Lattice points of prime norm `a² + b²`, in octant coordinates (`GaussTree` without the primes on the
axis). -/
def PrimeNormTree (a b : ℕ) : Prop := b ≤ a ∧ Nat.Prime (a ^ 2 + b ^ 2)

/-- One tree, at `(1, 1)`, of squared radius `1` blocks every slope in `[0, 1]`. -/
theorem primeNorm_blocked : LatticeSight.SlopesBlocked PrimeNormTree 2 1 := by
  have h := LatticeSight.slopesBlocked_of_coverOK (T := PrimeNormTree) (N := 2) (cn := 1) (cd := 1)
    (L := [⟨1, 1, 1, 1⟩]) (by norm_num) (by decide) ?_
  · simpa using h
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    norm_num [PrimeNormTree]

/-- **No prime-norm orchard is blocked below squared radius `1`**, however large: the slope `0` escapes,
because the lattice points `(k, 0)` on that line have norm `k²`, never prime (`not_prime_norm_mul`), and
every other lattice point is at squared distance at least `1` from it (`escape_le_of_ne`). With
`primeNorm_blocked`, the critical squared radius of this orchard is exactly `1`. -/
theorem primeNorm_escape {N r2 : ℝ} (h : LatticeSight.SlopesBlocked PrimeNormTree N r2) : 1 ≤ r2 := by
  refine LatticeSight.le_of_slopesBlocked h (t := 0) le_rfl zero_le_one ?_
  intro a b ht _
  have hne : (a : ℤ) * ((0 : ℕ) : ℤ) ≠ (b : ℤ) * ((1 : ℕ) : ℤ) := by
    push_cast
    intro he
    have hb : b = 0 := by omega
    subst hb
    exact LatticeSight.not_prime_norm_mul (p := 0) (q := 1) (k := a) (by norm_num)
      (by simpa using ht.2)
  have key := LatticeSight.escape_le_of_ne (a := (a : ℤ)) (b := (b : ℤ)) (p := 0) (q := 1) (by norm_num) hne
  push_cast at key
  norm_num at key ⊢
  linarith

/-! ## 3. The three gaps of `n √2` for the interval `[0, 1/3]` (`ThreeGap`)

For `α = √2` and `ε = 1/3`, the first `k ≥ 1` with `{k √2} ≤ 1/3` is `a = 3` and the first with
`{k √2} ≥ 2/3` is `b = 2`. So the returns `n ≥ 1` with `{n √2} ≤ 1/3` are spaced by `2`, `3` or `5`. -/

/-- `√2` lies between `7/5` and `17/12`. -/
lemma sqrt_two_bounds : (7 / 5 : ℝ) < sqrt 2 ∧ sqrt 2 < 17 / 12 := by
  have h2 : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `{k √2} = k √2 − m` when `m ≤ k √2 < m + 1`. -/
lemma fract_mul_sqrt_two {k : ℕ} {m : ℤ} (h0 : (m : ℝ) ≤ k * sqrt 2) (h1 : k * sqrt 2 < m + 1) :
    Int.fract ((k : ℝ) * sqrt 2) = k * sqrt 2 - m :=
  Int.fract_eq_iff.mpr ⟨by linarith, by linarith, m, by ring⟩

/-- `a = 3`: `{√2} ≈ 0.414` and `{2√2} ≈ 0.828` lie above `1/3`, `{3√2} ≈ 0.243` does not. -/
theorem ra_sqrt_two : ThreeGap.ra (sqrt 2) (1 / 3) = 3 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  obtain ⟨h1, hle, hmin⟩ := ThreeGap.ra_spec irrational_sqrt_two (by norm_num : (0 : ℝ) < 1 / 3)
  have f1 := fract_mul_sqrt_two (k := 1) (m := 1) (by push_cast; linarith) (by push_cast; linarith)
  have f2 := fract_mul_sqrt_two (k := 2) (m := 2) (by push_cast; linarith) (by push_cast; linarith)
  have f3 := fract_mul_sqrt_two (k := 3) (m := 4) (by push_cast; linarith) (by push_cast; linarith)
  rcases (by omega : ThreeGap.ra (sqrt 2) (1 / 3) = 1 ∨ ThreeGap.ra (sqrt 2) (1 / 3) = 2 ∨
      ThreeGap.ra (sqrt 2) (1 / 3) = 3 ∨ 3 < ThreeGap.ra (sqrt 2) (1 / 3)) with h | h | h | h
  · rw [h, f1] at hle
    push_cast at hle
    linarith
  · rw [h, f2] at hle
    push_cast at hle
    linarith
  · exact h
  · have h3 := hmin 3 (by norm_num) h
    rw [f3] at h3
    push_cast at h3
    linarith

/-- `b = 2`: `{√2} ≈ 0.414` lies below `2/3`, `{2√2} ≈ 0.828` does not. -/
theorem rb_sqrt_two : ThreeGap.rb (sqrt 2) (1 / 3) = 2 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  obtain ⟨h1, hge, hmin⟩ := ThreeGap.rb_spec irrational_sqrt_two (by norm_num : (0 : ℝ) < 1 / 3)
  have f1 := fract_mul_sqrt_two (k := 1) (m := 1) (by push_cast; linarith) (by push_cast; linarith)
  have f2 := fract_mul_sqrt_two (k := 2) (m := 2) (by push_cast; linarith) (by push_cast; linarith)
  rcases (by omega : ThreeGap.rb (sqrt 2) (1 / 3) = 1 ∨ ThreeGap.rb (sqrt 2) (1 / 3) = 2 ∨
      2 < ThreeGap.rb (sqrt 2) (1 / 3)) with h | h | h
  · rw [h, f1] at hge
    push_cast at hge
    linarith
  · exact h
  · have h2 := hmin 2 (by norm_num) h
    rw [f2] at h2
    push_cast at h2
    linarith

/-- **The three gaps.** Consecutive returns `n ≥ 1` with `{n √2} ≤ 1/3` are `2`, `3` or `5` apart
(`spacing_mem` with `a = 3`, `b = 2`, `a + b = 5`). -/
theorem spacing_sqrt_two {g : ℕ} (hg : ThreeGap.IsSpacing (sqrt 2) (1 / 3) g) :
    g = 2 ∨ g = 3 ∨ g = 5 := by
  have h := ThreeGap.spacing_mem irrational_sqrt_two (by norm_num) (by norm_num) hg
  rw [ra_sqrt_two, rb_sqrt_two] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  omega

/-- For every `N`, the empirical variance of the gaps between the returns in `1..N` is at most
`(a + b)² = 25` (`variance_le`). -/
example (N : ℕ) : ThreeGap.variance (ThreeGap.spacings (sqrt 2) (1 / 3) N) ≤ 25 := by
  have h := ThreeGap.variance_le irrational_sqrt_two (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) N
  rw [ra_sqrt_two, rb_sqrt_two] at h
  norm_num at h
  exact h

/-- From the start `x = 0` the first return to `[0, 1/3]` takes `3` steps: `0 ≤ ε − u`, where
`u = {3√2} = 3√2 − 4` (`ret`, `ret_spec`). -/
example : ThreeGap.ret (sqrt 2) (1 / 3) 0 = 3 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have f3 := fract_mul_sqrt_two (k := 3) (m := 4) (by push_cast; linarith) (by push_cast; linarith)
  have hu : ThreeGap.uu (sqrt 2) (1 / 3) = 3 * sqrt 2 - 4 := by
    unfold ThreeGap.uu
    rw [ra_sqrt_two, f3]
    norm_num
  have hc : (0 : ℝ) ≤ 1 / 3 - ThreeGap.uu (sqrt 2) (1 / 3) := by
    rw [hu]
    linarith
  unfold ThreeGap.ret
  rw [if_pos hc, ra_sqrt_two]

/-- A third of all `n` are returns: `#{1 ≤ n ≤ N : {n √2} ≤ 1/3} / N → 1/3` (`tendsto_cnt`). -/
example : Filter.Tendsto (fun N : ℕ => (ThreeGap.cnt (sqrt 2) 0 0 (1 / 3) N : ℝ) / N) Filter.atTop
    (nhds (1 / 3)) := by
  have h := ThreeGap.tendsto_cnt irrational_sqrt_two 0 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  rwa [sub_zero] at h

end WorkedExamples
