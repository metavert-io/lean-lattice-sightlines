# lean-lattice-sightlines

**Lattice points near lines, in Lean 4: Pólya's orchard, rational sight lines and three gaps.** Three small
libraries about one question: how close do the points of the integer lattice come to a line through the origin?
Every proof is checked by the Lean kernel using only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). No `sorry`, no new axioms, no `native_decide`.

- **Pólya's orchard** (`Visibility`). Stand at the origin of an orchard with a tree of radius `r ≤ 1/2` at every
  other lattice point. Every ray passes within `r/3` of a lattice point at distance at most `11/r` along the ray,
  so you cannot see far; and the same holds, with `1000/r³`, if lines of sight may be circular arcs.
- **Rational sight lines** (`LatticeSight`). Lattice points off the line of slope `p/q` stay at squared distance
  at least `1/(p² + q²)` from it. Finite orchards that block every line of sight are proved by small certificates
  that the kernel checks with `decide`. Worked example: the orchard of Gaussian primes.
- **Three gaps** (`ThreeGap`). For irrational `α`, the times `n` with `{nα} ≤ ε` (the lattice points just below
  the line `y = αx`) are spaced by at most three different gaps (Slater's theorem). Also: the proportion of
  `n ≤ N` with `{nα − c} ∈ [s, t]` tends to `t − s`, and the first-return time is given explicitly as a function
  of the starting point.

Pinned to Lean `v4.33.1` and Mathlib `v4.33.1`. Each library file imports only `Mathlib`. MIT License, for the
code and the documentation alike (one credited predicate is under the Apache License 2.0: see [Licences](#licences)).

[![build](https://github.com/metavert-io/lean-lattice-sightlines/actions/workflows/build.yml/badge.svg)](https://github.com/metavert-io/lean-lattice-sightlines/actions/workflows/build.yml)
[![Lean v4.33.1](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
<!-- TODO(release-day): add the Zenodo DOI badge here once Zenodo has minted the DOI. -->

## Contents

- [Why this is useful](#why-this-is-useful)
- [Install](#install)
- [Quick start](#quick-start)
- [What is in the repository](#what-is-in-the-repository)
- [How it works](#how-it-works)
- [Using the library in your project](#using-the-library-in-your-project)
- [Documentation](#documentation)
- [Notes and limitations](#notes-and-limitations)
- [Prior art and credit](#prior-art-and-credit)
- [How to cite](#how-to-cite)
- [Licences](#licences)
- [Contributing](#contributing)

## Why this is useful

Visibility in lattice orchards and the gaps of `nα mod 1` are classical topics in Diophantine approximation that
keep turning up in new questions (orchards of primes or Gaussian primes, curved lines of sight, return times of
rotations). Mathlib has Dirichlet's approximation theorem, which these libraries build on, but nothing yet on
orchards or on gaps. The libraries give definitions to state such questions with, quantitative lemmas with
explicit constants, and a certificate method that turns a finite search ("these trees block every slope") into a
kernel-checked proof.

## Install

You need:

- [elan](https://github.com/leanprover/elan), the Lean version manager. It installs the pinned Lean version by
  itself. On Linux and macOS:
  `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`
  (then open a new terminal); for other systems see the elan instructions.
- git, about 8 GB of free disk for Mathlib, and at least 8 GB of memory (16 GB is comfortable).
- Python 3 (optional), for the axiom check and the certificate finder.

There is nothing else to install: Lake, which comes with Lean, fetches Mathlib and its prebuilt files. New to Lean?
[lean-lang.org](https://lean-lang.org/) and
[Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) are good places to start.

## Quick start

```bash
git clone https://github.com/metavert-io/lean-lattice-sightlines
cd lean-lattice-sightlines
lake exe cache get    # download Mathlib and its prebuilt files (several minutes)
lake build            # build the library and the examples (about a minute)
```

The build ends with `Build completed successfully`. On the way it prints the types that `examples/Quickstart.lean`
asks for with `#check`, and some style warnings from Lean's and Mathlib's linters (they do not affect the proofs).
Then:

```bash
lake env lean examples/Quickstart.lean    # check one file: prints the types of the headline theorems
python3 scripts/check_axioms.py           # the axioms of the 18 headline theorems (a few minutes)
python3 examples/find_cover.py 1 25 26    # find a slope-cover certificate and print it as Lean code
```

A shortened version of [examples/Quickstart.lean](examples/Quickstart.lean) (it also checks on its own, in a
`.lean` file in the repository root):

```lean
import LatticeSightlines

-- Trees of radius 1/4: nothing farther than 1000 / (1/4)³ is visible along circular arcs.
example : Visibility.B (1 / 4) ≤ ENNReal.ofReal (1000 / (1 / 4) ^ 3) :=
  Visibility.B_le (by norm_num) (by norm_num)

-- The Gaussian-prime orchard: squared radius 1/10 blocks every slope with the trees of norm at most 101,
-- and nothing smaller ever does.
example : LatticeSight.SlopesBlocked LatticeSight.GaussTree 101 (1 / 10) :=
  LatticeSight.gauss_blocked_101

example {N r2 : ℝ} (h : LatticeSight.SlopesBlocked LatticeSight.GaussTree N r2) : 1 / 10 ≤ r2 :=
  LatticeSight.gauss_escape_third h

-- The returns of n √2 to [0, 1/3] are spaced by at most three different gaps.
example : {g | ThreeGap.IsSpacing (Real.sqrt 2) (1 / 3) g}.encard ≤ 3 :=
  ThreeGap.spacings_encard_le irrational_sqrt_two (by norm_num) (by norm_num)
```

[docs/examples.md](docs/examples.md) goes further: it proves that the returns of `n √2` to `[0, 1/3]` are spaced by
`2`, `3` or `5`, and that in Pólya's orchard with trees of radius `1/10` the trees within distance `√97 < 10` block
every line of sight with slope in `[0, 1]`, from a certificate found by `examples/find_cover.py`.

## What is in the repository

| Path | What it is |
|---|---|
| [LatticeSightlines/Visibility.lean](LatticeSightlines/Visibility.lean) | Pólya's orchard along straight rays and circular arcs (463 lines, namespace `Visibility`) |
| [LatticeSightlines/LatticeSight.lean](LatticeSightlines/LatticeSight.lean) | Rational sight lines, slope-cover certificates, the Gaussian-prime orchard (323 lines, namespace `LatticeSight`) |
| [LatticeSightlines/ThreeGap.lean](LatticeSightlines/ThreeGap.lean) | Three gaps for return times, equidistribution, the first-return map (1,085 lines, namespace `ThreeGap`) |
| [LatticeSightlines.lean](LatticeSightlines.lean) | Root module: `import LatticeSightlines` imports all three |
| [examples/Quickstart.lean](examples/Quickstart.lean) | One use of each library |
| [examples/WorkedExamples.lean](examples/WorkedExamples.lean) | Longer examples, explained in [docs/examples.md](docs/examples.md) |
| [examples/find_cover.py](examples/find_cover.py) | Greedy search for slope-cover certificates; prints Lean code for the kernel to check |
| [docs/](docs/) | [Usage guide](docs/usage.md), [API reference](docs/api.md), [worked examples](docs/examples.md) |
| [scripts/check_axioms.py](scripts/check_axioms.py) | Prints the axioms of the 18 headline theorems and fails on anything nonstandard |
| [scripts/check-public.sh](scripts/check-public.sh) | Pre-publication check (personal data, secrets) that the maintainers run before each push |
| [.github/workflows/build.yml](.github/workflows/build.yml) | CI: build, no `sorry`, axiom check |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The Lake project, pinned to Lean and Mathlib `v4.33.1` |
| [CITATION.cff](CITATION.cff), `.zenodo.json` | Citation metadata |
| [LICENSE](LICENSE), [NOTICE](NOTICE), [LICENSES/](LICENSES/) | Licences and third-party credit |
| [CONTRIBUTING.md](CONTRIBUTING.md), [CHANGELOG.md](CHANGELOG.md) | How to contribute; what changed in each version |

The main declarations, file by file:

| File | Headline results |
|---|---|
| `Visibility` | `arcPoint` (arcs of constant curvature), `IsVisible`, `B`, `polya_point` (a quantitative Pólya lemma), `arc_hits` (nearly straight arcs are blocked), `visible_norm_le` and `B_le` (`B(r) ≤ 1000/r³`), `final` |
| `LatticeSight` | `piece` (blocking is convex in the slope), `blocks_div_iff`, `escape_of_ne`, `not_prime_norm_mul`, `octant_le`, `Piece`, `coverOK`, `coverOK_sound`, `slopesBlocked_of_coverOK`; worked example `gauss_blocked_101`, `gauss_escape_third` |
| `ThreeGap` | `returnTime_mem` (Slater's three gaps), `spacing_mem`, `spacings_encard_le`, `variance_le`, `exists_good_den`, `tendsto_cnt` (equidistribution on intervals), `ret`, `ret_spec` (the first-return map) |

## How it works

- **Visibility.** `arcPoint φ κ t` is the point at arc length `t` on the arc that leaves the origin in direction
  `e^{iφ}` with signed curvature `κ` (`κ = 0` is the straight ray). `polya_point`, by Dirichlet's approximation
  theorem: for `0 < r ≤ 1/2` every ray from the origin passes within `r/3` of a nonzero lattice point whose
  coordinate along the ray lies in `(0, 11/r]`. `arc_hits`: an arc with `|κ| ≤ r³/500` comes within distance `r`
  of that lattice point before arc length `(π/2)(11/r)`. `visible_norm_le`: every point that can be seen from the
  origin along an arc avoiding the open tree disks lies within `1000/r³`; more curved arcs never leave a circle of
  diameter `2/|κ|`.
- **Rational sight lines.** Trees are closed disks of squared radius `c` at points `(a, b)` of the octant
  `0 ≤ b ≤ a`, and lines of sight have slopes `t ∈ [0, 1]` (the usual symmetry reduction, `octant_le`). The tree
  at `(a, b)` meets the line of slope `t` exactly when `(at − b)² ≤ c(1 + t²)`; for `c ≤ a²` this is convex in
  `t`, so a cover of `[0, 1]` by finitely many trees with rational breakpoints only has to be checked at the
  breakpoints. `coverOK` does that check in integer arithmetic and `coverOK_sound` turns a `true` into a
  proof. With trees at the Gaussian primes, squared radius `1/10` blocks every slope once the trees of norm at
  most `101` are planted (`gauss_blocked_101`), and nothing smaller ever does, because the ray of slope `1/3`
  misses every Gaussian prime (`gauss_escape_third`).
- **Three gaps.** For irrational `α` and `0 < ε < 1`, let `a` be the first `k ≥ 1` with `{kα} ≤ ε` and `b` the
  first with `{kα} ≥ 1 − ε`. From any start `x ∈ [0, ε]` the first return to `[0, ε]` under rotation by `α`
  takes `a`, `b` or `a + b` steps, so the gaps between consecutive returns take at most three values and their
  empirical variance is at most `(a + b)²`. The equidistribution of `nα − c` on intervals is proved with blocks
  of a good denominator `q` (`|qα − p| < 1/q`), without Fourier analysis.

[docs/api.md](docs/api.md) lists the main declarations of each module with a one-line description and explains how
the proofs fit together.

## Using the library in your project

1. **Copy a file.** Each file needs only `import Mathlib`. Keep its five-line header, which carries the licence
   and the citation (and, for `LatticeSight.lean`, see [NOTICE](NOTICE)).
2. **Depend on this repository** with Lake, at a tag:

   ```toml
   [[require]]
   name = "lattice_sightlines"
   git = "https://github.com/metavert-io/lean-lattice-sightlines"
   rev = "v1.0.0"
   ```

   Then run `lake update lattice_sightlines`, `lake exe cache get` and `lake build`, and import what you need:

   ```lean
   import LatticeSightlines              -- everything
   import LatticeSightlines.ThreeGap     -- or one file
   ```

   Your project then has to use the same Lean and Mathlib versions (`v4.33.1`). Other versions may need small
   fixes.

[docs/usage.md](docs/usage.md) has the details, the conventions of each module and a troubleshooting list.

## Documentation

- [docs/usage.md](docs/usage.md): requirements, building and checking, scratch files, using the library as a
  dependency, conventions, writing your own results, troubleshooting.
- [docs/api.md](docs/api.md): reference of the main definitions and theorems, module by module, and how they fit
  together.
- [docs/examples.md](docs/examples.md): worked examples, from Pólya's orchard at radius `1/10` to the three gaps
  of `n √2`, and how to find and check slope-cover certificates for orchards of your own.
- The Lean files themselves: every file starts with a module docstring, and every headline theorem has a
  docstring that says in words what it states.

## Notes and limitations

- The constants (`r/3`, `11/r`, `1000/r³`) are explicit but not sharp; straight lines of sight are known to be
  blocked at distance of order `1/r`, and the order of growth along arcs is not settled here.
- The two orchard files use different conventions: `Visibility` has open disks at every nonzero lattice point,
  `LatticeSight` has closed disks (squared radius `c`) at the points of a chosen set, in octant coordinates.
- `LatticeSight` states blocking for slopes in `[0, 1]` with trees in octant coordinates. For orchards with the
  symmetries of the square lattice this covers every direction (`octant_le` is the key step), but the reduction is
  not packaged as one theorem. `SlopesBlocked` bounds the norm `a² + b²` of the trees, and its orchard predicate
  should not contain `(0, 0)`.
- `LatticeSight` certificates are checked by kernel evaluation (`decide`); large certificates take time.
- `ThreeGap` assumes `α` irrational and `0 < ε < 1`; equidistribution is proved for intervals only (no general
  Weyl criterion). The numbers `a` and `b` are noncomputable definitions: their values for a given `α` are proved,
  not evaluated (see [docs/examples.md](docs/examples.md)).
- Building shows a few style warnings from Lean's and Mathlib's linters in `Visibility` and `ThreeGap` (unused
  `simp` arguments and variables, `<;>` that could be `;`, an unused `ring`, a `simpa` that could be `simp`). They
  do not affect the proofs.
- Nothing here has been proposed to Mathlib yet; names and conventions follow Mathlib's style only loosely.

## Prior art and credit

- **Lean libraries.** Mathlib provides Dirichlet's approximation theorem (`Real.exists_int_int_abs_mul_sub_le`,
  used in `Visibility`, and `Real.exists_nat_abs_mul_sub_round_le`, used in `ThreeGap`), and a general notion of
  visibility: two points see each other when no point of a given set lies strictly between them
  (`Mathlib.Analysis.Convex.Visible`).
  In December 2026 we also searched [TauCeti](https://github.com/TauCetiProject/TauCeti),
  [LeanPool](https://github.com/LeanPool/lean-pool) and Google DeepMind's
  [formal-papers](https://github.com/google-deepmind/formal-papers):
  - We found no formalization of Pólya's orchard problem or of visibility among lattice disks.
  - The three-gap theorem for the `N` points `{iα}`, `i < N` (the `N`-point theorem credited under Mathematics
    below), is in all three: LeanPool's `SteinhausThreeGap` (Dirk Kunert, 2026, by the first-return route),
    TauCeti's `TauCeti.Dynamics.Rotation.ThreeGap` (for every real `α`, rational or irrational) and formal-papers'
    `PaperLib.Dynamics.Circle.ThreeDistance` (irrational `α`, with exact gap lengths and multiplicities, through
    continued fractions).
    `ThreeGap` here proves the dual statement for return times (Slater's theorem), the variance bound and the
    first-return map; it does not prove the `N`-point theorem.
  - TauCeti proves Weyl's equidistribution theorem for linear flows (`TauCeti.Analysis.Fourier.Kronecker`). The
    equidistribution of `nα − c` on intervals here is an elementary proof of a special case of Weyl's theorem,
    included because the three-gap file uses it in the same notation.

  The searches were by keywords, so something may have been missed: please open an issue if you know of earlier
  work.
- **Mathematics.** The orchard problem is due to G. Pólya, *Zahlentheoretisches und wahrscheinlichkeitstheoretisches
  über die Sichtweite im Walde*, Arch. Math. Phys. (3) 27 (1918) 135–142. The three-gap theorem for return times
  is due to N. B. Slater, *The distribution of the integers N for which {θN} < φ*, Proc. Cambridge Philos. Soc. 46
  (1950) 525–534; the `N`-point theorem conjectured by Steinhaus was proved by Sós (1958), Surányi (1958) and
  Świerczkowski (1959).
- **Questions.** `Visibility` was written for [MathOverflow question 224015](https://mathoverflow.net/questions/224015)
  (how far can one see along circular arcs in Pólya's orchard?) and `LatticeSight` for
  [MathOverflow question 483584](https://mathoverflow.net/questions/483584) (Joseph O'Rourke: Pólya's orchard
  with trees at the Gaussian primes). The predicate `GaussTree` and the critical radii of the worked example follow
  the formal statement of question 483584 on [Left to Solve](https://lefttosolve.com), written by another
  contributor under the Apache License 2.0: see [NOTICE](NOTICE).
- **How it was made.** The Lean code was written by an AI agent pipeline (Claude Code, with OpenAI Codex workers
  filling in some lemmas; their helper namespaces are named `Aux1`, `Aux2`, …) under the direction of Jon Radoff;
  Claude Code also wrote the documentation. The Lean kernel checks every proof, but not that a definition means
  what its docstring says: read the definitions before relying on them.

## How to cite

If you use these libraries, please cite them. [CITATION.cff](CITATION.cff) has the same data (GitHub's "Cite this
repository" button reads it).

<!-- TODO(release-day): add doi = {10.5281/zenodo.…} to the BibTeX entry below once Zenodo has minted the DOI. -->

```bibtex
@software{radoff_lean_lattice_sightlines_2026,
  author  = {Radoff, Jon},
  title   = {lean-lattice-sightlines: {P}{\'o}lya's orchard, rational sight lines and three gaps in {Lean} 4},
  year    = {2026},
  version = {1.0.0},
  url     = {https://github.com/metavert-io/lean-lattice-sightlines}
}
```

## Licences

- MIT License, © 2026 Metavert LLC ([LICENSE](LICENSE)): the Lean files, the examples, the scripts, the workflow and
  the documentation (this README, `CONTRIBUTING.md`, `CHANGELOG.md` and everything in `docs/`).
- Third-party material: the one-line predicate `GaussTree` (and the same predicate as the `gauss` orchard of
  `examples/find_cover.py`) follows a Left to Solve statement under the Apache License 2.0 ([NOTICE](NOTICE),
  [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt)).

## Contributing

Issues and pull requests are welcome: corrections, sharper constants, new orchards and certificates, ports to newer
Mathlib versions. See [CONTRIBUTING.md](CONTRIBUTING.md) for how to build, test and run the checks, and
[CHANGELOG.md](CHANGELOG.md) for what changed in each version.
