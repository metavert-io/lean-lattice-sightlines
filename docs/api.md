# API reference

The library has three Lean modules. Each imports only `Mathlib` and declares its own namespace:

| Module | Namespace | Topic |
|---|---|---|
| [`LatticeSightlines.Visibility`](../LatticeSightlines/Visibility.lean) | `Visibility` | Pólya's orchard: how far one can see along straight lines and circular arcs |
| [`LatticeSightlines.LatticeSight`](../LatticeSightlines/LatticeSight.lean) | `LatticeSight` | rays of rational slope, slope-cover certificates, the Gaussian-prime orchard |
| [`LatticeSightlines.ThreeGap`](../LatticeSightlines/ThreeGap.lean) | `ThreeGap` | Slater's three-gap theorem for return times, equidistribution, the first-return map |

`import LatticeSightlines` imports all three. The modules do not depend on each other; they share a theme (lattice
points near a line through the origin), not code.

This page lists the main declarations with a one-line description each and says how they fit together. The exact
statements are in the source files, where every headline theorem has a docstring; in an editor, hover over a name or
use `#check @Visibility.polya_point` to see its full type. Declarations in the namespaces `Visibility.Aux1`,
`ThreeGap.Aux1`, `ThreeGap.Aux2` and `ThreeGap.Aux3` are helper lemmas for the proofs, not part of the interface, and
may change. The theorems marked ✓ are the 18 targets of `scripts/check_axioms.py`.

Contents: [Visibility](#latticesightlinesvisibility) · [LatticeSight](#latticesightlineslatticesight) ·
[ThreeGap](#latticesightlinesthreegap) · [Notation](#notation-used-on-this-page)

## `LatticeSightlines.Visibility`

**Setting.** The plane is `ℂ`. The trees are the open disks of radius `r` around the nonzero lattice points
`(m, n) ∈ ℤ²`, and the observer stands at the origin. A line of sight is a straight ray or a circular arc that starts
at the origin, parametrized by arc length. The main result: for `0 < r ≤ 1/2`, nothing farther than `1000 / r³` is
visible, so the visibility distance is polynomial in `1/r` even when lines of sight may bend.

### Definitions

| Name | Type | Meaning |
|---|---|---|
| `arcPoint φ κ t` | `ℝ → ℝ → ℝ → ℂ` | The point at arc length `t` on the arc that leaves the origin in direction `exp (i φ)` with constant signed curvature `κ`. `κ = 0` gives the straight ray `t · exp (i φ)`; otherwise the arc is a unit-speed circle of radius `1 / \|κ\|` through the origin. |
| `InTree r z` | `ℝ → ℂ → Prop` | `z` is at distance less than `r` from some nonzero lattice point. |
| `IsVisible r z` | `ℝ → ℂ → Prop` | Some arc `arcPoint φ κ`, followed for arc length `T ≥ 0`, runs from the origin to `z` without entering a tree. |
| `B r` | `ℝ → ENNReal` | The visibility distance: the supremum of `‖z‖` over visible `z`, as an extended nonnegative real. |

### Theorems

| Name | Statement in words |
|---|---|
| `arcPoint_re`, `arcPoint_im` | For `κ ≠ 0`: the coordinates of `arcPoint φ κ t` are the forward coordinate `sin (κ t) / κ` and the sideways coordinate `(1 − cos (κ t)) / κ`, rotated by `φ`. |
| `arcPoint_zero_re`, `arcPoint_zero_im` | For `κ = 0`: `arcPoint φ 0 t = (t cos φ, t sin φ)`. |
| `dist_frame` | Distances between points written in the rotated frame `(cos φ, sin φ)`, `(−sin φ, cos φ)` are Euclidean distances of their coordinates. |
| `norm_arcPoint_le_two_div` | For `κ ≠ 0`: `‖arcPoint φ κ t‖ ≤ 2 / \|κ\|` (the arc stays inside its circle). |
| `norm_arcPoint_le` | For `t ≥ 0`: `‖arcPoint φ κ t‖ ≤ t` (unit speed). |
| `polya_point` ✓ | For `0 < r ≤ 1/2` and every `φ`, a nonzero lattice point has forward coordinate `m cos φ + n sin φ ∈ (0, 11/r]` and sideways coordinate `\|−m sin φ + n cos φ\| ≤ r/3`. |
| `arc_hits` ✓ | If moreover `\|κ\| ≤ r³/500`, the arc `arcPoint φ κ` comes within distance `< r` of that lattice point at some arc length `t ∈ [0, (π/2)(11/r)]`. |
| `visible_norm_le` ✓ | For `0 < r ≤ 1/2`, every visible `z` has `‖z‖ ≤ 1000 / r³`. |
| `B_le` ✓ | For `0 < r ≤ 1/2`, `B r ≤ 1000 / r³`. |
| `final` ✓ | There are `C` and `k` with `B r ≤ C / r ^ k` for all `0 < r ≤ 1/2` (the big-O form; `C = 1000`, `k = 3`). |

### How they fit together

1. `polya_point` is Pólya's lemma with explicit constants. Its proof (the helper `Aux1.ray`) applies Dirichlet's
   approximation theorem from Mathlib (`Real.exists_int_int_abs_mul_sub_le`) to the slope of the ray, after swapping
   the coordinates when `|cos φ| < 1/2`.
2. `arc_hits` follows a nearly straight arc alongside the ray: by the intermediate value theorem the arc reaches the
   lattice point's forward coordinate at some arc length `t`, Jordan's inequality bounds `t ≤ (π/2) · 11/r`, and
   `1 − cos x ≤ x²/2` bounds the sideways drift by `31r/100`, so the arc passes within `r/3 + 31r/100 < r` of the
   lattice point.
3. `visible_norm_le` splits on the curvature. If `|κ| ≤ r³/500`, the arc enters a tree by arc length
   `(π/2)(11/r)` (`arc_hits`), so a visible point is at most that far away (`norm_arcPoint_le`). Otherwise the whole
   arc lies within `2/|κ| < 1000/r³` of the origin (`norm_arcPoint_le_two_div`).
4. `B_le` takes the supremum, and `final` restates it with the constants hidden.

## `LatticeSightlines.LatticeSight`

**Setting.** Trees are closed disks of squared radius `c` at lattice points `(a, b)` of the octant `0 ≤ b ≤ a`
(natural numbers), and lines of sight are the lines `y = t x` with slope `t ∈ [0, 1]`. The tree at `(a, b)` blocks
the slope `t` when

```
(a t − b)² ≤ c (1 + t²),
```

that is, when its squared distance `(a t − b)² / (1 + t²)` from the line is at most `c`. By the symmetries of the
square lattice, one octant of slopes is enough for symmetric orchards (`octant_le`). An orchard is any predicate
`T : ℕ → ℕ → Prop` on octant points; the norm of `(a, b)` is `a² + b²`.

### Blocking and escaping

| Name | Statement in words |
|---|---|
| `piece` ✓ | Convexity: if `c ≤ a²` and the tree `(a, b)` blocks the slopes `s` and `e`, it blocks every slope between them. |
| `blocks_div_iff` | At a rational slope `p / q`, blocking is the polynomial inequality `(a p − b q)² ≤ c (q² + p²)`. |
| `escape_of_ne` ✓ | A lattice point off the line of slope `p / q` (`a p ≠ b q`) does not block that slope when `c < 1 / (q² + p²)`. |
| `escape_le_of_ne` | The boundary case: such a point is at squared distance at least `1 / (q² + p²)` from the line. |
| `not_prime_norm_mul` | The lattice points `k (q, p)` on the line of slope `p / q` have norm `k² (q² + p²)`, which is never prime when `q² + p²` is not prime. |
| `octant_le` ✓ | For `t ∈ [0, 1]`, the octant representative `(max \|x\| \|y\|, min \|x\| \|y\|)` of a point is at least as close to the line of slope `t` as the point itself. |

### Slope-cover certificates

A certificate is a list of pieces `⟨a, b, p, q⟩`. Read in order, each piece says: the tree at `(a, b)` blocks every
slope from the previous breakpoint (initially `0/1`) up to `p / q`. The last breakpoint must be at least `1`. The
squared radius is `cn / cd`, so that everything is checked in integer arithmetic.

| Name | Type or statement |
|---|---|
| `Piece` | `structure` with fields `a b p q : ℕ`. |
| `okAt cn cd a b p q` | `Bool`: the tree `(a, b)` blocks the slope `p / q` at squared radius `cn / cd`. |
| `pieceOK cn cd p₀ q₀ x` | `Bool`: `x.q > 0`, convexity `cn ≤ cd · x.a²`, and `okAt` at both ends `p₀ / q₀` and `x.p / x.q`. |
| `coverOK cn cd p₀ q₀ L` | `Bool`: every piece of `L` passes `pieceOK`, consecutive pieces share breakpoints, and the last ends at or beyond `1`. |
| `okAt_real`, `pieceOK_spec` | Soundness of `okAt` and of `pieceOK` over the reals. |
| `coverOK_sound` ✓ | If `coverOK cn cd p₀ q₀ L = true` (`cd > 0`, `q₀ > 0`), every slope in `[p₀ / q₀, 1]` is blocked by a tree of `L` at squared radius `cn / cd`. |
| `SlopesBlocked T N c` | `Prop`: every slope in `[0, 1]` is blocked at squared radius `c` by a tree of `T` of norm at most `N`. `T` should not contain `(0, 0)`. |
| `SlopesBlocked.mono` | Blocking survives a larger `N` and a larger `c`. |
| `slopesBlocked_of_coverOK` ✓ | A checked certificate (`coverOK cn cd 0 1 L = true`) whose trees lie in `T` within norm `N` gives `SlopesBlocked T N (cn / cd)`. |
| `le_of_slopesBlocked` | One escaping slope gives a lower bound: if every tree of `T` within norm `N` is at squared distance at least `c` from the line of slope `t` (that is, `c (1 + t²) ≤ (a t − b)²`), then `SlopesBlocked T N r2` forces `c ≤ r2`. |

### Worked example: the Gaussian-prime orchard

| Name | Statement in words |
|---|---|
| `GaussTree a b` | `(a, b)` is a Gaussian prime in the octant: `b ≤ a`, and `a² + b²` is prime or `b = 0` with `a` a prime `≡ 3 mod 4`. (Credited third-party definition: see [NOTICE](../NOTICE).) |
| `gauss_cover_101` | The certificate for squared radius `1/10` with trees of norm at most `101`, checked by `decide`. |
| `gauss_covers_small` | The certificates for squared radii `1, 9/26, 9/50, 9/82` with trees of norm at most `2, 9, 17, 37`. |
| `gauss_cover_rejects` | A wrong certificate is rejected: at `9/27 < 9/26`, `coverOK` answers `false`. |
| `gauss_blocked_101` ✓ | `SlopesBlocked GaussTree 101 (1/10)`. |
| `gauss_escape_third` ✓ | Any `SlopesBlocked GaussTree N r2` has `r2 ≥ 1/10`: the slope `1/3` contains no Gaussian prime. |

### How they fit together

- **Upper bounds** (an orchard blocks every line of sight): write a certificate, let `decide` evaluate `coverOK`
  (integer arithmetic on the numbers in the certificate), and apply `slopesBlocked_of_coverOK`. Its proof
  goes through `coverOK_sound`, which checks each piece with `pieceOK_spec`, which combines `okAt_real` at the two
  ends with the convexity lemma `piece`. You still prove that the trees of the certificate belong to the orchard
  (usually `norm_num` or `decide`). Certificates can be found by a search such as
  [`examples/find_cover.py`](../examples/find_cover.py); nothing the search does needs to be trusted.
- **Lower bounds** (some line of sight escapes): pick a rational slope `p / q` that contains no tree of the orchard,
  show `a p ≠ b q` for its trees (for prime-type orchards, `not_prime_norm_mul`), and combine `escape_le_of_ne` with
  `le_of_slopesBlocked`. `gauss_escape_third` is the model.
- [`docs/examples.md`](examples.md) has worked examples of both, for orchards of your own.

## `LatticeSightlines.ThreeGap`

**Setting.** `{x}` is the fractional part `Int.fract x`, `α` is irrational and `0 < ε < 1`. A return is an `n ≥ 1`
with `{nα} ≤ ε`, that is, a lattice point `(n, ⌊nα⌋)` just below the line `y = α x`. Two numbers control
everything: `a`, the first `k ≥ 1` with `{kα} ≤ ε`, and `b`, the first `k ≥ 1` with `{kα} ≥ 1 − ε`. The docstrings
number the steps: K1–K13 (three gaps), E0–E4 (equidistribution), R1–R2 (first-return map).

### Returns and the three gaps

| Name | Type or statement |
|---|---|
| `IsNear α ε n` | `Prop`: `n` is a return, `{nα} ≤ ε`. |
| `IsSpacing α ε g` | `Prop`: `g = n' − n` for consecutive returns `1 ≤ n < n'`. |
| `ra α ε`, `rb α ε` | `ℕ`: the numbers `a` and `b` above (`0` if there is none; noncomputable, defined with `Nat.find`). |
| `exists_fract_le`, `exists_fract_ge` | K1, K2: some `k ≥ 1` has `{kα} ≤ ε`; some has `{kα} ≥ 1 − ε`. |
| `ra_spec`, `rb_spec` | K3, K4: `ra` and `rb` are at least `1`, have the defining property, and are the first such `k`. |
| `fract_pos` | K5: `{kα} > 0` for `k ≥ 1`. |
| `late_of_gt_b`, `late_of_gt_a` | K6, K7: certain values of `{kα}` after `b` (resp. `a`) force `k ≥ a + b`. |
| `returnTime_mem` ✓ | K8, **Slater's theorem**: from any `x ∈ [0, ε]`, the first `k ≥ 1` with `{x + kα} ≤ ε` is `a`, `b` or `a + b`. |
| `spacing_mem` ✓ | K9: every spacing between consecutive returns is `a`, `b` or `a + b`. |
| `spacings_encard_le` ✓ | K10: the set of spacings has at most three elements. |
| `spacings α ε N` | `List ℕ`: the spacings between consecutive returns in `1..N`, in order. |
| `variance l` | `ℝ`: the empirical variance `mean(d²) − mean(d)²` of a list (`0` for the empty list). |
| `mem_spacings` | K11: every entry of `spacings α ε N` satisfies `IsSpacing`. |
| `variance_le_sq` | K12: a list with entries at most `M` has variance at most `M²`. |
| `variance_le` ✓ | K13: `variance (spacings α ε N) ≤ (a + b)²` for every `N`. |

### Equidistribution of `nα − c` on intervals

| Name | Type or statement |
|---|---|
| `cnt α c s t N` | `ℕ`: the number of `1 ≤ n ≤ N` with `s ≤ {nα − c} ≤ t`. |
| `exists_good_den` | E0: there are arbitrarily large `q` with `\|qα − p\| < 1/q` for some `p` coprime to `q`. |
| `card_spaced_ge` | E1: of the `q` equally spaced points `{z + k/q}`, at least `q (B − A) − 2` lie in `[A, B] ⊆ [0, 1]`. |
| `card_spaced_perm` | E1b: for `p` coprime to `q`, the points `{z + jp/q}`, `j < q`, are the points `{z + k/q}` in another order. |
| `block_ge` | E2: when `\|qα − p\| < 1/q` with `p` coprime to `q`, every block of `q` consecutive `n` has at least `q (t − s) − 4` points `{nα − c}` in `[s, t] ⊆ [0, 1]`. |
| `cnt_ge` | E3: `N (t − s) − 4N/q − q ≤ cnt α c s t N`. |
| `tendsto_cnt` ✓ | E4: for `0 ≤ s ≤ t ≤ 1`, `cnt α c s t N / N → t − s` as `N → ∞`. |

### The first-return map

| Name | Type or statement |
|---|---|
| `uu α ε`, `ww α ε` | `ℝ`: `u = {aα}` and `w = {bα}`. |
| `uw_facts` | R1: the inequalities between `u`, `w` and `ε` behind the three-gap structure, such as `u ≤ ε`, `1 − ε ≤ w < 1` and `ε < u + 1 − w`. |
| `ret α ε x` | `ℕ`: `a` if `x ≤ ε − u`, else `b` if `x ≥ 1 − w`, else `a + b`. |
| `ret_spec` ✓ | R2: for `x ∈ [0, ε]`, `ret α ε x ≥ 1`, `{x + ret α ε x · α} ≤ ε`, and no smaller `k ≥ 1` returns. |

### How they fit together

1. **Three gaps.** K1–K4 show that `a` and `b` exist and pin them down. K6 and K7 are the heart: after `b`, a value
   of `{kα}` above `{bα}` forces `k ≥ a + b`, and after `a`, a value below `{aα}` does too. `returnTime_mem` then
   compares the three candidate times `a`, `b`, `a + b` from a start `x`, and `spacing_mem`, `spacings_encard_le`
   and `variance_le` follow by shifting the start to a return.
2. **Equidistribution.** `exists_good_den` comes from Mathlib's
   `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`. For such a `q`, the `q` points `{(m + j)α − c}`,
   `j < q`, are within `1/q` of the equally spaced points `{z + jp/q}` (`card_spaced_perm`, `card_spaced_ge`), which
   gives `block_ge`. Summing over blocks gives `cnt_ge`, and `tendsto_cnt` squeezes the proportion between the lower
   bounds for `[s, t]` and for the two complementary intervals. No Fourier analysis is used.
3. **First-return map.** `uw_facts` collects the inequalities, and `ret_spec` checks that the case split in `ret`
   picks the right one of the three times that `returnTime_mem` allows.

To compute `a` and `b` for a particular `α` and `ε`, use `ra_spec` and `rb_spec` with bounds on the fractional parts
`{kα}`: `ra` and `rb` are noncomputable, so `#eval` and `decide` do not apply. The worked example in
[`docs/examples.md`](examples.md) shows this for `α = √2`, `ε = 1/3`.

## Notation used on this page

- `{x}`: fractional part, `Int.fract x` in Lean.
- `‖z‖`: norm (absolute value) of a complex number.
- `|x|`: absolute value of a real number.
- `ENNReal`: the extended nonnegative reals `[0, ∞]` (`ℝ≥0∞` in Mathlib).
- `√2`: `Real.sqrt 2`.
