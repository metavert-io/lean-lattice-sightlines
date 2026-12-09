/-
Part of lean-lattice-sightlines (https://github.com/metavert-io/lean-lattice-sightlines).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-lattice-sightlines (2026), https://github.com/metavert-io/lean-lattice-sightlines.
-/
import LatticeSightlines

/-!
# Quickstart

One use of each file. Build with `lake build`, or check this file alone with
`lake env lean examples/Quickstart.lean`.
-/

open Real

/-! ## Pólya's orchard (`Visibility`)

Trees are the open disks of radius `r` around the nonzero lattice points of `ℂ`. Every ray from the origin
passes within `r/3` of a lattice point at forward distance at most `11/r`, and the same is true, up to a
constant, for circular arcs: nothing farther than `1000/r³` can be seen along any arc. -/

example (φ : ℝ) :
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ 0 < (m : ℝ) * cos φ + n * sin φ ∧
      (m : ℝ) * cos φ + n * sin φ ≤ 11 / (1 / 4) ∧ |-(m : ℝ) * sin φ + n * cos φ| ≤ (1 / 4) / 3 :=
  Visibility.polya_point (by norm_num) (by norm_num) φ

example : Visibility.B (1 / 4) ≤ ENNReal.ofReal (1000 / (1 / 4) ^ 3) :=
  Visibility.B_le (by norm_num) (by norm_num)

/-! ## Rational sight lines (`LatticeSight`)

With trees at the Gaussian primes, squared radius `1/10` blocks every line of sight once the orchard
reaches norm `101` (a slope-cover certificate checked by `decide`), and nothing smaller ever does: the ray
of slope `1/3` misses every Gaussian prime. -/

example : LatticeSight.SlopesBlocked LatticeSight.GaussTree 101 (1 / 10) :=
  LatticeSight.gauss_blocked_101

example {N r2 : ℝ} (h : LatticeSight.SlopesBlocked LatticeSight.GaussTree N r2) : 1 / 10 ≤ r2 :=
  LatticeSight.gauss_escape_third h

/-! ## Three gaps for return times (`ThreeGap`)

For irrational `α` and `0 < ε < 1`, the times `n` with `{nα} ≤ ε` are spaced by at most three different
gaps, and the proportion of `n ≤ N` with `{nα − c} ∈ [s, t]` tends to `t − s`. -/

example : {g | ThreeGap.IsSpacing (sqrt 2) (1 / 3) g}.encard ≤ 3 :=
  ThreeGap.spacings_encard_le irrational_sqrt_two (by norm_num) (by norm_num)

example : Filter.Tendsto (fun N : ℕ => (ThreeGap.cnt (sqrt 2) 0 0 (1 / 2) N : ℝ) / N) Filter.atTop
    (nhds (1 / 2 - 0)) :=
  ThreeGap.tendsto_cnt irrational_sqrt_two 0 le_rfl (by norm_num) (by norm_num)

/-! The headline theorems, for browsing: -/

#check @Visibility.polya_point
#check @Visibility.arc_hits
#check @Visibility.visible_norm_le
#check @LatticeSight.coverOK_sound
#check @LatticeSight.escape_of_ne
#check @ThreeGap.returnTime_mem
#check @ThreeGap.spacing_mem
#check @ThreeGap.variance_le
#check @ThreeGap.ret_spec
