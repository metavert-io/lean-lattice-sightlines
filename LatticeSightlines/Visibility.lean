/-
Part of lean-lattice-sightlines (https://github.com/metavert-io/lean-lattice-sightlines).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-lattice-sightlines (2026), https://github.com/metavert-io/lean-lattice-sightlines.
-/
import Mathlib

/-!
# Visibility along rays and circular arcs among lattice disks

Pólya's orchard with straight and curved lines of sight, written for MathOverflow question 224015,
which asks how far one can see along circular arcs (boomerangs) in Pólya's orchard. The plane is `ℂ`.

* `arcPoint φ κ t`: the point at arclength `t` on the arc leaving the origin in direction
  `exp (i φ)` with constant signed curvature `κ` (`κ = 0`: the straight ray), with its frame
  coordinates (`arcPoint_re`, `arcPoint_im`, `arcPoint_zero_re`, `arcPoint_zero_im`), distances in
  the rotated frame (`dist_frame`), and the bounds `‖arcPoint φ κ t‖ ≤ t` (unit speed) and
  `≤ 2 / |κ|` (the circle's diameter).
* `polya_point`: a quantitative Pólya orchard lemma by Dirichlet approximation: for `r ≤ 1/2`
  every ray from the origin passes within `r/3` of a nonzero lattice point whose forward
  coordinate lies in `(0, 11/r]`.
* `arc_hits`: an arc of curvature `|κ| ≤ r³/500` comes within distance `< r` of that lattice point
  before arclength `(π/2)(11/r)` (Jordan's inequality and `1 − cos x ≤ x²/2`).
* `visible_norm_le`, `B_le`: points visible from the origin along arcs that avoid the open disks of
  radius `r` around nonzero lattice points lie within `1000 / r³`.

## References

* G. Pólya, *Zahlentheoretisches und wahrscheinlichkeitstheoretisches über die Sichtweite im Walde*,
  Arch. Math. Phys. (3) 27 (1918), 135–142.
-/

namespace Visibility


/-- The point at arc length `t` on the arc that leaves the origin in direction `exp (i φ)` with constant
signed curvature `κ`. For `κ = 0` this is the straight ray `t ↦ t · exp (i φ)`; otherwise it is
`exp (i φ) (exp (i κ t) − 1) / (i κ)`, a unit-speed circle of radius `1 / |κ|` through the origin
(turning left for `κ > 0`). -/
noncomputable def arcPoint (φ κ t : ℝ) : ℂ :=
  if κ = 0 then (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  else Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) - 1) /
    ((κ : ℂ) * Complex.I)

/-- `z` lies in a tree: it is at distance less than `r` from some nonzero lattice point `(m, n)`. The trees
are the open disks of radius `r` around the nonzero lattice points; the observer stands at the origin. -/
def InTree (r : ℝ) (z : ℂ) : Prop :=
  ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ dist z ⟨(m : ℝ), (n : ℝ)⟩ < r

/-- `z` is visible from the origin: some straight or circular arc `arcPoint φ κ`, followed from arc length
`0` to some `T ≥ 0`, runs from the origin to `z` without entering a tree. -/
def IsVisible (r : ℝ) (z : ℂ) : Prop :=
  ∃ φ κ T : ℝ, 0 ≤ T ∧ arcPoint φ κ T = z ∧ ∀ t ∈ Set.Icc 0 T, ¬ InTree r (arcPoint φ κ t)

/-- How far one can see: the supremum of `‖z‖` over the points `z` visible from the origin, as an
extended nonnegative real (`ENNReal`), so that it is defined whether or not the visible set is bounded. -/
noncomputable def B (r : ℝ) : ENNReal :=
  ⨆ (z : ℂ) (_ : IsVisible r z), ENNReal.ofReal ‖z‖



open Real

/-! ## Coordinates of the arc -/

/-- Real part of a curved arc (`κ ≠ 0`): the forward coordinate `sin (κ t) / κ` and the sideways
coordinate `(1 − cos (κ t)) / κ`, rotated by the angle `φ`. -/
theorem arcPoint_re (φ κ t : ℝ) (hκ : κ ≠ 0) :
    (arcPoint φ κ t).re = cos φ * (sin (κ * t) / κ) - sin φ * ((1 - cos (κ * t)) / κ) := by
  simp [arcPoint, hκ, Complex.div_re, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, Complex.normSq_apply]
  field_simp
  <;> ring

/-- Imaginary part of a curved arc (`κ ≠ 0`), in the same coordinates as `arcPoint_re`. -/
theorem arcPoint_im (φ κ t : ℝ) (hκ : κ ≠ 0) :
    (arcPoint φ κ t).im = sin φ * (sin (κ * t) / κ) + cos φ * ((1 - cos (κ * t)) / κ) := by
  simp only [arcPoint, if_neg hκ, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, mul_one, one_mul]
  field_simp
  <;> ring

/-- Real part of the straight ray (`κ = 0`): `t cos φ`. -/
theorem arcPoint_zero_re (φ t : ℝ) : (arcPoint φ 0 t).re = t * cos φ := by
  simp [arcPoint, Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]

/-- Imaginary part of the straight ray (`κ = 0`): `t sin φ`. -/
theorem arcPoint_zero_im (φ t : ℝ) : (arcPoint φ 0 t).im = t * sin φ := by
  simp [arcPoint, Complex.exp_mul_I, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]

/-- Distance from a point given in the frame `(cos φ, sin φ)`, `(-sin φ, cos φ)`. -/
theorem dist_frame (φ x y s w : ℝ) :
    dist (⟨x * cos φ - y * sin φ, x * sin φ + y * cos φ⟩ : ℂ)
      ⟨s * cos φ - w * sin φ, s * sin φ + w * cos φ⟩ = Real.sqrt ((x - s) ^ 2 + (y - w) ^ 2) := by
  rw [Complex.dist_eq_re_im]
  congr 1
  dsimp
  linear_combination ((x - s) ^ 2 + (y - w) ^ 2) * (sin_sq_add_cos_sq φ)

/-! ## Norm bounds -/

/-- A curved arc never gets farther from the origin than `2 / |κ|`, the diameter of its circle. -/
theorem norm_arcPoint_le_two_div (φ κ t : ℝ) (hκ : κ ≠ 0) : ‖arcPoint φ κ t‖ ≤ 2 / |κ| := by
  have hbound : ‖Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc
      ‖Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤
          ‖Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  simp only [arcPoint, if_neg hκ, norm_div, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, one_mul, mul_one]
  exact div_le_div_of_nonneg_right hbound (abs_nonneg κ)

/-- Unit speed: after arc length `t ≥ 0` an arc is at distance at most `t` from the origin. -/
theorem norm_arcPoint_le (φ κ t : ℝ) (ht : 0 ≤ t) : ‖arcPoint φ κ t‖ ≤ t := by
  by_cases hκ : κ = 0
  · subst hκ
    have h1 := arcPoint_zero_re φ t
    have h2 := arcPoint_zero_im φ t
    have hsq : ‖arcPoint φ 0 t‖ ^ 2 = t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
      linear_combination t ^ 2 * sin_sq_add_cos_sq φ
    nlinarith [norm_nonneg (arcPoint φ 0 t)]
  · have h1 := arcPoint_re φ κ t hκ
    have h2 := arcPoint_im φ κ t hκ
    have hcos := Real.one_sub_sq_div_two_le_cos (x := κ * t)
    set S := sin (κ * t) / κ with hS
    set C := (1 - cos (κ * t)) / κ with hC
    have hSC : S ^ 2 + C ^ 2 = (2 - 2 * cos (κ * t)) / κ ^ 2 := by
      rw [hS, hC, div_pow, div_pow, ← add_div]
      congr 1
      linear_combination sin_sq_add_cos_sq (κ * t)
    have hsq : ‖arcPoint φ κ t‖ ^ 2 = S ^ 2 + C ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
      linear_combination (S ^ 2 + C ^ 2) * sin_sq_add_cos_sq φ
    have hk2 : 0 < κ ^ 2 := by positivity
    have hle : ‖arcPoint φ κ t‖ ^ 2 ≤ t ^ 2 := by
      rw [hsq, hSC, div_le_iff₀ hk2]
      nlinarith [hcos]
    nlinarith [norm_nonneg (arcPoint φ κ t)]

/-! ## A lattice point near every ray (Dirichlet) -/

namespace Aux1

lemma ray {r a b : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hu : a ^ 2 + b ^ 2 = 1) (ha : 1 / 2 ≤ |a|)
    (ha1 : |a| ≤ 1) (hb1 : |b| ≤ 1) :
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ 0 < (m : ℝ) * a + n * b ∧
      (m : ℝ) * a + n * b ≤ 11 / r ∧ |-(m : ℝ) * b + n * a| ≤ r / 3 := by
  let N : ℕ := ⌈3 / r⌉₊
  have hNlo : 3 / r ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) ≤ 3 / r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hNp : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast this
  obtain ⟨j, k, hk0, hkN, happ⟩ := Real.exists_int_int_abs_mul_sub_le (b / a) hNp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkpos : (0 : ℝ) ≤ k := by linarith
  have hkbound : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hden : (0 : ℝ) < N + 1 := by positivity
  have heps : 1 / ((N : ℝ) + 1) ≤ r / 3 := by
    apply (div_le_iff₀ hden).2
    have hNr : 3 ≤ (N : ℝ) * r := (div_le_iff₀ hr0).1 hNlo
    nlinarith
  have ha0 : a ≠ 0 := by
    intro h
    norm_num [h] at ha
  let e : ℝ := (j : ℝ) * a - k * b
  let d : ℝ := (k : ℝ) * a + j * b
  have heq : e = -a * ((k : ℝ) * (b / a) - j) := by
    dsimp [e]
    field_simp
    <;> ring
  have he : |e| ≤ r / 3 := by
    rw [heq, abs_mul, abs_neg]
    calc
      |a| * |(k : ℝ) * (b / a) - j| ≤ 1 * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul ha1 happ (abs_nonneg _) (by norm_num)
      _ ≤ r / 3 := by simpa using heps
  have hprod : a * d = (k : ℝ) + b * e := by
    dsimp [d, e]
    nlinarith [congrArg (fun x : ℝ => (k : ℝ) * x) hu]
  have hbe : |b * e| ≤ r / 3 := by
    rw [abs_mul]
    calc
      |b| * |e| ≤ 1 * (r / 3) := mul_le_mul hb1 he (abs_nonneg _) (by norm_num)
      _ = r / 3 := one_mul _
  have hd0 : d ≠ 0 := by
    intro hd
    have hlow := (abs_le.mp hbe).1
    rw [hd, mul_zero] at hprod
    linarith
  have hdlim : |d| ≤ 11 / r := by
    have hab : |a| * |d| ≤ (N : ℝ) + r / 3 := by
      calc
        |a| * |d| = |a * d| := (abs_mul _ _).symm
        _ = |(k : ℝ) + b * e| := congrArg abs hprod
        _ ≤ |(k : ℝ)| + |b * e| := abs_add_le _ _
        _ ≤ (N : ℝ) + r / 3 := by rw [abs_of_nonneg hkpos]; linarith
    have hdsmall : |d| ≤ 2 * ((N : ℝ) + r / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg d)]
    have hrr : r * r ≤ 1 / 4 := by nlinarith
    have hNr : (N : ℝ) * r ≤ 3 + r := by
      have := (mul_le_mul_of_nonneg_right hNhi hr0.le)
      have hdiv : (3 / r) * r = 3 := div_mul_cancel₀ _ hr0.ne'
      nlinarith
    apply (le_div_iff₀ hr0).2
    have := mul_le_mul_of_nonneg_right hdsmall hr0.le
    nlinarith
  have hkne : k ≠ 0 := ne_of_gt hk0
  rcases lt_or_gt_of_ne hd0 with hd | hd
  · refine ⟨-k, -j, ?_, ?_, ?_, ?_⟩
    · intro h
      have hfst := congrArg Prod.fst h
      simp only [Prod.fst, neg_eq_zero] at hfst
      exact hkne hfst
    · push_cast
      dsimp [d] at hd
      linarith
    · push_cast
      rw [abs_of_neg hd] at hdlim
      dsimp [d] at hdlim
      linarith
    · push_cast
      have he' : -(- (k : ℝ)) * b + -(j : ℝ) * a = -e := by dsimp [e]; ring
      rw [he', abs_neg]
      exact he
  · refine ⟨k, j, ?_, hd, hdlim.trans' (le_abs_self d), ?_⟩
    · intro h
      exact hkne (congrArg Prod.fst h)
    · convert he using 1 <;> congr 1 <;> dsimp [e] <;> ring

end Aux1

/-- **Pólya's lemma, with explicit constants.** For `0 < r ≤ 1/2` and every direction `φ` there is a
nonzero lattice point `(m, n)` whose coordinate along the ray, `m cos φ + n sin φ`, lies in `(0, 11/r]`
and whose distance from the ray's line, `|−m sin φ + n cos φ|`, is at most `r/3`. So every ray from the
origin passes within `r/3` of a lattice point at distance at most `11/r` along the ray. The proof uses
Dirichlet's approximation theorem. -/
theorem polya_point {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (φ : ℝ) :
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ 0 < (m : ℝ) * cos φ + n * sin φ ∧
      (m : ℝ) * cos φ + n * sin φ ≤ 11 / r ∧ |-(m : ℝ) * sin φ + n * cos φ| ≤ r / 3 := by
  have hu := Real.sin_sq_add_cos_sq φ
  have hs : |sin φ| ≤ 1 := Real.abs_sin_le_one φ
  have hc : |cos φ| ≤ 1 := Real.abs_cos_le_one φ
  by_cases h : 1 / 2 ≤ |cos φ|
  · exact Aux1.ray hr0 hr (by nlinarith) h hc hs
  · have hsin : 1 / 2 ≤ |sin φ| := by
      have hcos0 := abs_nonneg (cos φ)
      have hsin0 := abs_nonneg (sin φ)
      have hcos2 := sq_abs (cos φ)
      have hsin2 := sq_abs (sin φ)
      nlinarith
    obtain ⟨m, n, hmn, hp, hL, hw⟩ := Aux1.ray hr0 hr hu hsin hs hc
    refine ⟨n, m, ?_, ?_, ?_, ?_⟩
    · intro hzero
      apply hmn
      have hn := congrArg Prod.fst hzero
      have hm := congrArg Prod.snd hzero
      exact Prod.ext hm hn
    · nlinarith
    · nlinarith
    · have he : -(n : ℝ) * sin φ + m * cos φ = - (-(m : ℝ) * cos φ + n * sin φ) := by ring
      rw [he, abs_neg]
      exact hw

/-! ## Nearly straight arcs hit the tree near the ray -/

/-- **Nearly straight arcs are blocked.** Let `0 < r ≤ 1/2` and let `(m, n)` be a lattice point as in
`polya_point` for the direction `φ` (forward coordinate in `(0, 11/r]`, sideways coordinate at most `r/3`
in absolute value). Then every arc leaving the origin in direction `φ` with curvature `|κ| ≤ r³/500`
comes within distance less than `r` of `(m, n)`, so it enters that tree, at some arc length
`t ∈ [0, (π/2)(11/r)]`. -/
theorem arc_hits {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {φ κ : ℝ} (hκ : |κ| ≤ r ^ 3 / 500)
    {m n : ℤ} (hs : 0 < (m : ℝ) * cos φ + n * sin φ) (hsL : (m : ℝ) * cos φ + n * sin φ ≤ 11 / r)
    (hw : |-(m : ℝ) * sin φ + n * cos φ| ≤ r / 3) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ π / 2 * (11 / r) ∧ dist (arcPoint φ κ t) ⟨(m : ℝ), (n : ℝ)⟩ < r := by
  set s := (m : ℝ) * cos φ + n * sin φ with hsdef
  set w := -(m : ℝ) * sin φ + n * cos φ with hwdef
  have hpi1 : 1 ≤ π / 2 := by linarith [pi_gt_three]
  have hpi2 : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hv : (⟨(m : ℝ), (n : ℝ)⟩ : ℂ) =
      ⟨s * cos φ - w * sin φ, s * sin φ + w * cos φ⟩ := by
    apply Complex.ext
    · simp only [hsdef, hwdef]
      linear_combination (-(m : ℝ)) * sin_sq_add_cos_sq φ
    · simp only [hsdef, hwdef]
      linear_combination (-(n : ℝ)) * sin_sq_add_cos_sq φ
  by_cases hκ0 : κ = 0
  · refine ⟨s, hs.le, ?_, ?_⟩
    · have : 0 < 11 / r := by positivity
      nlinarith
    · subst hκ0
      have hp : arcPoint φ 0 s = ⟨s * cos φ - 0 * sin φ, s * sin φ + 0 * cos φ⟩ := by
        apply Complex.ext
        · rw [arcPoint_zero_re]; ring
        · rw [arcPoint_zero_im]; ring
      rw [hp, hv, dist_frame]
      have : Real.sqrt ((s - s) ^ 2 + (0 - w) ^ 2) = |w| := by
        rw [sub_self, sq, zero_mul, zero_add, zero_sub, neg_sq, Real.sqrt_sq_eq_abs]
      rw [this]
      linarith
  · set a := |κ| with ha
    have ha0 : 0 < a := abs_pos.2 hκ0
    -- the forward coordinate as a function of a
    have hF : ∀ t : ℝ, sin (κ * t) / κ = sin (a * t) / a := by
      intro t
      rcases lt_or_gt_of_ne hκ0 with h | h
      · rw [ha, abs_of_neg h, neg_mul, sin_neg, div_neg, neg_div, neg_neg]
      · rw [ha, abs_of_pos h]
    have hG : ∀ t : ℝ, |(1 - cos (κ * t)) / κ| = (1 - cos (a * t)) / a := by
      intro t
      have h1 : 0 ≤ 1 - cos (κ * t) := by linarith [cos_le_one (κ * t)]
      have hca : cos (a * t) = cos (κ * t) := by
        rcases lt_or_gt_of_ne hκ0 with h | h
        · rw [ha, abs_of_neg h, neg_mul, cos_neg]
        · rw [ha, abs_of_pos h]
      rw [hca, abs_div, abs_of_nonneg h1, ha]
    have hbig : s ≤ 1 / a := by
      have hr3 : r ^ 3 ≤ r / 4 := by
        have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
        have h5 := mul_le_mul_of_nonneg_left hr2 hr0.le
        have h6 : r ^ 3 = r * r ^ 2 := by ring
        linarith
      have h1 : 11 / r ≤ 1 / a := by
        rw [div_le_div_iff₀ hr0 ha0]
        linarith
      linarith
    -- intermediate value theorem
    have hcont : ContinuousOn (fun t => sin (a * t) / a) (Set.Icc 0 (π / (2 * a))) :=
      ((continuous_sin.comp (continuous_const.mul continuous_id)).div_const a).continuousOn
    have hend : sin (a * (π / (2 * a))) / a = 1 / a := by
      rw [show a * (π / (2 * a)) = π / 2 by field_simp, sin_pi_div_two]
    have hIVT := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ π / (2 * a)) hcont
    have hmem : s ∈ Set.Icc ((fun t => sin (a * t) / a) 0) ((fun t => sin (a * t) / a) (π / (2 * a))) := by
      simp only [mul_zero, sin_zero, zero_div]
      rw [hend]
      exact ⟨hs.le, hbig⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hts⟩ := hIVT hmem
    simp only at hts
    have hat0 : 0 ≤ a * t := by positivity
    have hat1 : a * t ≤ π / 2 := by
      have := mul_le_mul_of_nonneg_left ht1 ha0.le
      rwa [show a * (π / (2 * a)) = π / 2 by field_simp] at this
    -- Jordan: t ≤ (π/2) s
    have hjord := Real.mul_le_sin hat0 hat1
    have hsin : sin (a * t) = a * s := by
      field_simp at hts
      linarith
    have htle : t ≤ π / 2 * s := by
      rw [hsin] at hjord
      have h2 : 2 / π * (a * t) ≤ a * s := hjord
      have : a * (2 / π * t) ≤ a * s := by linarith
      have h3 : 2 / π * t ≤ s := le_of_mul_le_mul_left this ha0
      have hpi := pi_pos
      have h4 : t = π / 2 * (2 / π * t) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    refine ⟨t, ht0, ?_, ?_⟩
    · have : π / 2 * s ≤ π / 2 * (11 / r) := mul_le_mul_of_nonneg_left hsL (by positivity)
      linarith
    · -- sideways deviation
      have hcos := Real.one_sub_sq_div_two_le_cos (x := a * t)
      have hy : (1 - cos (a * t)) / a ≤ a * t ^ 2 / 2 := by
        rw [div_le_iff₀ ha0]
        nlinarith
      have hy2 : a * t ^ 2 / 2 ≤ 31 * r / 100 := by
        have h1 : t ^ 2 ≤ (π / 2 * s) ^ 2 := pow_le_pow_left₀ ht0 htle 2
        have h2 : (π / 2 * s) ^ 2 ≤ (π / 2 * (11 / r)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsL (by positivity)) 2
        have h3 : a * t ^ 2 ≤ r ^ 3 / 500 * (π / 2 * (11 / r)) ^ 2 := by
          calc a * t ^ 2 ≤ a * (π / 2 * (11 / r)) ^ 2 :=
                mul_le_mul_of_nonneg_left (h1.trans h2) ha0.le
            _ ≤ r ^ 3 / 500 * (π / 2 * (11 / r)) ^ 2 :=
                mul_le_mul_of_nonneg_right hκ (by positivity)
        have h4 : r ^ 3 / 500 * (π / 2 * (11 / r)) ^ 2 = 121 * π ^ 2 * r / 2000 := by
          field_simp
          ring
        rw [h4] at h3
        nlinarith
      have hp : arcPoint φ κ t =
          ⟨sin (κ * t) / κ * cos φ - (1 - cos (κ * t)) / κ * sin φ,
            sin (κ * t) / κ * sin φ + (1 - cos (κ * t)) / κ * cos φ⟩ := by
        apply Complex.ext
        · rw [arcPoint_re φ κ t hκ0]; ring
        · rw [arcPoint_im φ κ t hκ0]; ring
      rw [hp, hv, dist_frame, hF t, hts, sub_self, sq, zero_mul, zero_add, Real.sqrt_sq_eq_abs]
      have hyabs := hG t
      calc |(1 - cos (κ * t)) / κ - w| ≤ |(1 - cos (κ * t)) / κ| + |w| := abs_sub _ _
        _ < r := by rw [hyabs]; linarith

/-! ## Every visible point is within `1000 / r ^ 3` -/

/-- **How far one can see along arcs.** For `0 < r ≤ 1/2`, every point visible from the origin along a
straight or circular arc that avoids the open disks of radius `r` around the nonzero lattice points lies
within distance `1000 / r³` of the origin. Arcs with `|κ| ≤ r³/500` are blocked early (`arc_hits`);
more curved arcs stay inside a circle of diameter `2 / |κ|` (`norm_arcPoint_le_two_div`). -/
theorem visible_norm_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {z : ℂ} (hz : IsVisible r z) :
    ‖z‖ ≤ 1000 / r ^ 3 := by
  obtain ⟨φ, κ, T, hT, rfl, hvis⟩ := hz
  have hr3 : 0 < r ^ 3 := by positivity
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hpi := pi_lt_four
  by_cases hκ : |κ| ≤ r ^ 3 / 500
  · obtain ⟨m, n, hmn, hs, hsL, hw⟩ := polya_point hr0 hr φ
    obtain ⟨t, ht0, htL, hdist⟩ := arc_hits hr0 hr hκ hs hsL hw
    have htT : T < t := by
      by_contra h
      push Not at h
      exact hvis t ⟨ht0, h⟩ ⟨m, n, hmn, hdist⟩
    have h1 := norm_arcPoint_le φ κ T hT
    have h2 : π / 2 * (11 / r) ≤ 1000 / r ^ 3 := by
      rw [show π / 2 * (11 / r) = (11 * π / 2 * r ^ 2) / r ^ 3 by field_simp]
      apply div_le_div_of_nonneg_right _ hr3.le
      nlinarith [pi_pos]
    linarith
  · push Not at hκ
    have hκ0 : κ ≠ 0 := by
      intro h
      rw [h, abs_zero] at hκ
      linarith
    have h1 := norm_arcPoint_le_two_div φ κ T hκ0
    have h2 : 2 / |κ| ≤ 1000 / r ^ 3 := by
      rw [div_le_div_iff₀ (abs_pos.2 hκ0) hr3]
      nlinarith
    linarith

/-- **The visibility distance is polynomial in `1/r`.** There are constants `C` and `k` such that
`B r ≤ C / r ^ k` for every `0 < r ≤ 1/2`: nothing farther than `C / r ^ k` is visible along straight
lines or circular arcs. The proof takes `C = 1000` and `k = 3` (see `B_le`). -/
theorem final :
    ∃ (C : ℝ) (k : ℕ), ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → B r ≤ ENNReal.ofReal (C / r ^ k) := by
  refine ⟨1000, 3, fun r hr0 hr => ?_⟩
  unfold B
  refine iSup₂_le fun z hz => ?_
  exact ENNReal.ofReal_le_ofReal (visible_norm_le hr0 hr hz)

/-- The explicit bound behind `final`: for `0 < r ≤ 1/2`, the visibility distance `B r` is at most
`1000 / r³`. -/
theorem B_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) : B r ≤ ENNReal.ofReal (1000 / r ^ 3) := by
  unfold B
  exact iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (visible_norm_le hr0 hr hz)

/-! ## Small examples -/

/-- The straight ray at angle `0` is the positive real axis. -/
example (t : ℝ) : arcPoint 0 0 t = (t : ℂ) := by
  simp [arcPoint]

/-- With trees of radius `1/4`, nothing farther than `64000` is visible along circular arcs. -/
example : B (1 / 4) ≤ ENNReal.ofReal (1000 / (1 / 4) ^ 3) :=
  B_le (by norm_num) (by norm_num)

end Visibility
