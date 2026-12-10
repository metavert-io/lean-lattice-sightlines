# Worked examples

This page walks through [`examples/WorkedExamples.lean`](../examples/WorkedExamples.lean), which `lake build` checks
along with the library, and through [`examples/find_cover.py`](../examples/find_cover.py), which finds slope-cover
certificates. The Lean code below is copied from that file (MIT License, like this page and the rest of the
repository apart from the one predicate credited in [NOTICE](../NOTICE)). To check it yourself after
`lake exe cache get` and `lake build`:

```bash
lake env lean examples/WorkedExamples.lean
```

No output means that Lean accepted every proof. For a shorter tour, one use of each library, see
[`examples/Quickstart.lean`](../examples/Quickstart.lean).

Contents: [1. Pólya's orchard at radius 1/10](#1-pólyas-orchard-at-radius-110) ·
[2. Slope-cover certificates for orchards of your own](#2-slope-cover-certificates-for-orchards-of-your-own) ·
[3. The three gaps of n√2](#3-the-three-gaps-of-n2) · [Try it yourself](#try-it-yourself)

## 1. Pólya's orchard at radius 1/10

Module: `Visibility`. The trees are the open disks of radius `r = 1/10` around the nonzero lattice points, and the
observer stands at the origin. The library's theorems take `r` as a parameter with `0 < r ≤ 1/2`; here we
instantiate them.

**Straight rays.** `polya_point` gives, for every direction `φ`, a lattice point `(m, n)` with forward coordinate in
`(0, 11/r]` and sideways coordinate at most `r/3`. With `r = 1/10` the numbers become `110` and `1/30`; two
rewrites tidy them up:

```lean
example (φ : ℝ) :
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ 0 < (m : ℝ) * cos φ + n * sin φ ∧
      (m : ℝ) * cos φ + n * sin φ ≤ 110 ∧ |-(m : ℝ) * sin φ + n * cos φ| ≤ 1 / 30 := by
  have h := Visibility.polya_point (r := 1 / 10) (by norm_num) (by norm_num) φ
  have e1 : (11 : ℝ) / (1 / 10) = 110 := by norm_num
  have e2 : (1 / 10 : ℝ) / 3 = 1 / 30 := by norm_num
  rwa [e1, e2] at h
```

**Nearly straight arcs.** `arc_hits` takes the lattice point from `polya_point` and an arc of curvature
`|κ| ≤ r³/500` in the same direction, and finds an arc length at which the arc is inside that point's tree. Chaining
the two:

```lean
example (φ κ : ℝ) (hκ : |κ| ≤ (1 / 10 : ℝ) ^ 3 / 500) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 55 * π ∧ Visibility.InTree (1 / 10) (Visibility.arcPoint φ κ t) := by
  obtain ⟨m, n, hmn, hs, hsL, hw⟩ :=
    Visibility.polya_point (r := 1 / 10) (by norm_num) (by norm_num) φ
  obtain ⟨t, ht0, htL, hd⟩ := Visibility.arc_hits (by norm_num) (by norm_num) hκ hs hsL hw
  refine ⟨t, ht0, ?_, m, n, hmn, hd⟩
  have e : π / 2 * (11 / (1 / 10 : ℝ)) = 55 * π := by ring
  linarith
```

`InTree r z` unfolds to "there are `m, n` with `(m, n) ≠ (0, 0)` and `dist z ⟨m, n⟩ < r`", which is why the anonymous
constructor can end with `m, n, hmn, hd`.

**Every arc.** `visible_norm_le` covers all arcs at once: nothing farther than `1000/r³ = 10⁶` is visible. Strongly
curved arcs are no help, because an arc of curvature `κ` never leaves a circle of diameter `2/|κ|`.

```lean
example (z : ℂ) (hz : Visibility.IsVisible (1 / 10) z) : ‖z‖ ≤ 1000000 :=
  calc ‖z‖ ≤ 1000 / (1 / 10) ^ 3 := Visibility.visible_norm_le (by norm_num) (by norm_num) hz
    _ = 1000000 := by norm_num
```

The library also states this in big-O form: `Visibility.final` says that there are `C` and `k` with
`B r ≤ ENNReal.ofReal (C / r ^ k)` for all `0 < r ≤ 1/2`, where `B r` is the supremum of `‖z‖` over visible `z`.

## 2. Slope-cover certificates for orchards of your own

Module: `LatticeSight`. Here trees are closed disks of squared radius `c` at points `(a, b)` of the octant
`0 ≤ b ≤ a`, lines of sight are the lines `y = t x` with `t ∈ [0, 1]`, and an orchard is any predicate on octant
points.

### Pólya's orchard at radius 1/10

Pólya's orchard has a tree at every nonzero lattice point:

```lean
def AllTree (a b : ℕ) : Prop := b ≤ a ∧ 0 < a
```

**Step 1: find a certificate.** A certificate is a list of pieces `⟨a, b, p, q⟩`: the tree at `(a, b)` blocks every
slope from the previous breakpoint (the first piece starts at `0`) up to `p / q`, and the last breakpoint is `1`.
The script `examples/find_cover.py` searches for one greedily: from the current slope it takes the tree that blocks
it and reaches farthest, and ends the piece at the largest fraction with denominator at most `--maxden` that the
tree still blocks. For squared radius `1/100` (radius `1/10`) and trees of norm at most `200`:

```bash
python3 examples/find_cover.py 1 100 200 --maxden 40
```

```text
-- 25 pieces, largest tree norm 97
example : LatticeSight.coverOK 1 100 0 1
    [⟨1, 0, 1, 10⟩, ⟨9, 1, 4, 33⟩, ⟨8, 1, 3, 22⟩, ⟨7, 1, 5, 32⟩, ⟨6, 1, 2, 11⟩, ⟨5, 1, 7, 32⟩, ⟨9, 2, 7, 30⟩, ⟨4, 1, 8, 29⟩, ⟨7, 2, 3, 10⟩, ⟨3, 1, 7, 19⟩, ⟨8, 3, 12, 31⟩, ⟨5, 2, 8, 19⟩, ⟨7, 3, 15, 34⟩, ⟨9, 4, 5, 11⟩, ⟨2, 1, 5, 9⟩, ⟨7, 4, 17, 29⟩, ⟨5, 3, 23, 37⟩, ⟨8, 5, 23, 36⟩, ⟨3, 2, 12, 17⟩, ⟨7, 5, 19, 26⟩, ⟨4, 3, 25, 32⟩, ⟨5, 4, 33, 40⟩, ⟨6, 5, 29, 34⟩, ⟨7, 6, 7, 8⟩, ⟨1, 1, 1, 1⟩] = true := by
  decide
```

The first piece says that the tree at `(1, 0)` blocks the slopes `[0, 1/10]`; the second that the tree at `(9, 1)`
blocks `[1/10, 4/33]`; and so on up to `(1, 1)`, which blocks `[7/8, 1]`. With the default `--maxden 12` the search
gets stuck near the slope `1/9`, where the pieces are too short for breakpoints with small denominators; the
script then says so and suggests a larger `--maxden`.

**Step 2: let the kernel check it.** `coverOK` checks every piece at its two ends in integer arithmetic (and that
`c ≤ a²`, which makes blocking convex in the slope, so the ends suffice). `decide` evaluates it:

```lean
def allCert : List LatticeSight.Piece :=
  [⟨1, 0, 1, 10⟩, ⟨9, 1, 4, 33⟩, ⟨8, 1, 3, 22⟩, ⟨7, 1, 5, 32⟩, ⟨6, 1, 2, 11⟩, ⟨5, 1, 7, 32⟩,
    ⟨9, 2, 7, 30⟩, ⟨4, 1, 8, 29⟩, ⟨7, 2, 3, 10⟩, ⟨3, 1, 7, 19⟩, ⟨8, 3, 12, 31⟩, ⟨5, 2, 8, 19⟩,
    ⟨7, 3, 15, 34⟩, ⟨9, 4, 5, 11⟩, ⟨2, 1, 5, 9⟩, ⟨7, 4, 17, 29⟩, ⟨5, 3, 23, 37⟩, ⟨8, 5, 23, 36⟩,
    ⟨3, 2, 12, 17⟩, ⟨7, 5, 19, 26⟩, ⟨4, 3, 25, 32⟩, ⟨5, 4, 33, 40⟩, ⟨6, 5, 29, 34⟩, ⟨7, 6, 7, 8⟩,
    ⟨1, 1, 1, 1⟩]

lemma allCert_ok : LatticeSight.coverOK 1 100 0 1 allCert = true := by
  decide
```

A certificate that does not work is rejected. The same trees do not block at the smaller squared radius `1/101`
(the tree at `(4, 1)` no longer blocks the end `8/29` of its piece):

```lean
lemma allCert_rejected : LatticeSight.coverOK 1 101 0 1 allCert = false := by
  decide
```

**Step 3: turn the check into a theorem.** `slopesBlocked_of_coverOK` needs the checked certificate and a proof that
its trees belong to the orchard within the norm bound. For a concrete list that is another finite check:

```lean
theorem all_blocked_97 : LatticeSight.SlopesBlocked AllTree 97 (1 / 100) := by
  have h := LatticeSight.slopesBlocked_of_coverOK (T := AllTree) (N := 97) (by norm_num) allCert_ok ?_
  · simpa using h
  · intro x hx
    -- the trees of the certificate lie in the orchard and within norm 97: a finite check
    have hall : ∀ y ∈ allCert, y.b ≤ y.a ∧ 0 < y.a ∧ y.a ^ 2 + y.b ^ 2 ≤ 97 := by decide
    obtain ⟨h1, h2, h3⟩ := hall x hx
    exact ⟨⟨h1, h2⟩, by exact_mod_cast h3⟩
```

So trees of radius `1/10` at the lattice points within distance `√97 < 10` of the observer block every line of
sight with slope in `[0, 1]`, and by the symmetries of the lattice every other line of sight too (that last step is
not formalized here). Compare `polya_point`, which works for every `r` but for `r = 1/10` only promises a lattice
point at distance at most `110` along each ray.

### An orchard with critical squared radius exactly 1

For lower bounds, take the lattice points of prime norm:

```lean
def PrimeNormTree (a b : ℕ) : Prop := b ≤ a ∧ Nat.Prime (a ^ 2 + b ^ 2)
```

**Upper bound.** A single tree, at `(1, 1)`, of squared radius `1` blocks every slope in `[0, 1]`; the certificate
has one piece, `⟨1, 1, 1, 1⟩`, and `python3 examples/find_cover.py 1 1 2 --orchard primenorm` finds it.

```lean
theorem primeNorm_blocked : LatticeSight.SlopesBlocked PrimeNormTree 2 1 := by
  have h := LatticeSight.slopesBlocked_of_coverOK (T := PrimeNormTree) (N := 2) (cn := 1) (cd := 1)
    (L := [⟨1, 1, 1, 1⟩]) (by norm_num) (by decide) ?_
  · simpa using h
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    norm_num [PrimeNormTree]
```

**Lower bound.** No orchard of this kind, however large, is blocked at a smaller squared radius: the slope `0`
escapes. The lattice points `(k, 0)` on that line have norm `k²`, which is never prime (`not_prime_norm_mul` with
`p = 0`, `q = 1`), and every other lattice point is at squared distance at least `1/(1² + 0²) = 1` from it
(`escape_le_of_ne`). `le_of_slopesBlocked` turns the escaping slope into the bound:

```lean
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
```

The two theorems together say that the critical squared radius of the prime-norm orchard is exactly `1`. The
library's Gaussian-prime example (`gauss_blocked_101` and `gauss_escape_third`) follows the same pattern with
the critical value `1/10`, the escaping slope `1/3` and a six-piece certificate, which the finder reproduces
exactly:

```bash
python3 examples/find_cover.py 1 10 101 --orchard gauss    # prints the certificate gauss_cover_101
```

## 3. The three gaps of n√2

Module: `ThreeGap`. Take `α = √2` and `ε = 1/3`. The returns, the `n ≥ 1` with `{n √2} ≤ 1/3`, are
`3, 5, 8, 10, 15, 17, 20, 22, 27, …`, with gaps `2, 3, 2, 5, 2, 3, 2, 5, …`. Slater's theorem says that only
`a`, `b` and `a + b` can occur, where `a` is the first `k ≥ 1` with `{k √2} ≤ 1/3` and `b` the first with
`{k √2} ≥ 2/3`:

| `k` | `k √2` | `{k √2}` |
|---:|---:|---:|
| 1 | 1.414… | 0.414… |
| 2 | 2.828… | 0.828… (`≥ 2/3`, so `b = 2`) |
| 3 | 4.242… | 0.242… (`≤ 1/3`, so `a = 3`) |

So the gaps are `2`, `3` and `5`. In Lean, `ra` and `rb` are noncomputable (`Nat.find`), so their values are proved
from bounds on `√2` and the characterizations `ra_spec` and `rb_spec`.

**Bounds and fractional parts.** `7/5 < √2 < 17/12` is enough, and a small lemma computes `{k √2}` once the
integer part is known:

```lean
lemma sqrt_two_bounds : (7 / 5 : ℝ) < sqrt 2 ∧ sqrt 2 < 17 / 12 := by
  have h2 : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma fract_mul_sqrt_two {k : ℕ} {m : ℤ} (h0 : (m : ℝ) ≤ k * sqrt 2) (h1 : k * sqrt 2 < m + 1) :
    Int.fract ((k : ℝ) * sqrt 2) = k * sqrt 2 - m :=
  Int.fract_eq_iff.mpr ⟨by linarith, by linarith, m, by ring⟩
```

**`a = 3`.** `ra_spec` says that `ra` is at least `1`, returns, and that every smaller `k ≥ 1` does not. So
`ra = 1` and `ra = 2` contradict the values of `{√2}` and `{2√2}`, and `ra > 3` contradicts `{3√2} ≤ 1/3`:

```lean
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
```

`rb_sqrt_two : ThreeGap.rb (sqrt 2) (1 / 3) = 2` is proved the same way from `rb_spec` (see the file).

**The gaps.** With `a` and `b` known, `spacing_mem` gives the three gaps:

```lean
theorem spacing_sqrt_two {g : ℕ} (hg : ThreeGap.IsSpacing (sqrt 2) (1 / 3) g) :
    g = 2 ∨ g = 3 ∨ g = 5 := by
  have h := ThreeGap.spacing_mem irrational_sqrt_two (by norm_num) (by norm_num) hg
  rw [ra_sqrt_two, rb_sqrt_two] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  omega
```

The file also derives, in the same way:

- the variance of the gaps between the returns in `1..N` is at most `(a + b)² = 25`, for every `N` (`variance_le`);
- from the start `x = 0` the first return takes `ret (√2) (1/3) 0 = 3` steps, because `0 ≤ ε − u` with
  `u = {3√2} = 3√2 − 4 ≈ 0.243` (`ret`); the return map is `3` on `[0, ε − u] ≈ [0, 0.091]`, `2` on
  `[1 − w, ε] ≈ [0.172, 1/3]` with `w = {2√2}`, and `5` in between;
- a third of all `n` are returns: `#{1 ≤ n ≤ N : {n √2} ≤ 1/3} / N → 1/3` (`tendsto_cnt` with `c = 0`, `s = 0`,
  `t = 1/3`).

## Try it yourself

- Find certificates for two more critical radii of the Gaussian-prime orchard, which the library checks in
  `gauss_covers_small` (the finder may choose other breakpoints than the library; both are accepted):

  ```bash
  python3 examples/find_cover.py 9 26 9 --orchard gauss
  python3 examples/find_cover.py 9 50 17 --orchard gauss
  ```

  Paste a printed `example` into a scratch file below `import LatticeSightlines` and run
  `lake env lean` on it (see [usage.md](usage.md#experiment-in-a-scratch-file)).
- Add your own orchard to `ORCHARDS` in `examples/find_cover.py` (for example lattice points with both coordinates
  prime), find a certificate, and prove `SlopesBlocked` for it as in section 2.
- Redo section 3 for another irrational, such as `√3` (irrational by `Nat.Prime.irrational_sqrt`) or the golden
  ratio `Real.goldenRatio` (irrational by `Real.goldenRatio_irrational`), and see which three gaps appear for
  `ε = 1/3`.
