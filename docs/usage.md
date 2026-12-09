# Usage guide

How to build the libraries, check them, use them from your own Lean project, and write new results with them.
For the declarations themselves see [api.md](api.md); for longer examples see [examples.md](examples.md).

Contents: [Requirements](#requirements) · [Build and check](#build-and-check) ·
[Experiment in a scratch file](#experiment-in-a-scratch-file) · [Use it in your project](#use-it-in-your-project) ·
[Conventions](#conventions) · [Writing your own results](#writing-your-own-results) ·
[Troubleshooting](#troubleshooting) · [Continuous integration](#continuous-integration)

## Requirements

- **elan**, the Lean version manager. It reads the file `lean-toolchain` and installs the pinned Lean version
  (`v4.33.1`) by itself the first time you run `lake` in the repository. Install it once, following the
  [elan instructions](https://github.com/leanprover/elan#installation); on Linux and macOS that is

  ```bash
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
  ```

  then open a new terminal so that `lake` is on your `PATH`.
- **git**, to clone the repository and, through Lake, Mathlib and its dependencies.
- About **8 GB of disk** for Mathlib's sources and prebuilt files, and at least **8 GB of memory**; 16 GB is
  comfortable. Every Lean process that loads Mathlib uses several gigabytes, and `lake build` checks the three
  library files in parallel. With less memory, build one module at a time (see [Troubleshooting](#troubleshooting)).
- **Python 3** (standard library only), for `scripts/check_axioms.py` and `examples/find_cover.py`. Optional.
- An editor is optional: [VS Code](https://code.visualstudio.com/) with the Lean 4 extension shows goals and types
  as you move through a proof. Open the repository folder itself, so that the editor finds `lakefile.toml`.

## Build and check

```bash
git clone https://github.com/metavert-io/lean-lattice-sightlines
cd lean-lattice-sightlines
lake exe cache get    # download Mathlib and its prebuilt files (several minutes)
lake build            # build the three libraries and both example files (about a minute)
```

`lake exe cache get` first clones the pinned Mathlib and its dependencies into `.lake/packages`, then downloads
Mathlib's compiled files, so that `lake build` only compiles this repository's own files. The build ends with
`Build completed successfully`. On the way it prints the types that `examples/Quickstart.lean` asks for with
`#check`, and some style warnings from Lean's and Mathlib's linters in `Visibility.lean` and `ThreeGap.lean`
(unused `simp` arguments and variables, `<;>` that could be `;`, an unused `ring`, a `simpa` that could be
`simp`); they do not affect the proofs.

Other useful commands, all run from the repository root:

```bash
lake build LatticeSightlines.ThreeGap          # build one module (and what it imports)
lake env lean examples/Quickstart.lean         # check one file against the built libraries
lake env lean LatticeSightlines/ThreeGap.lean  # each library file also checks on its own: it imports only Mathlib
python3 scripts/check_axioms.py                # print the axioms of the 18 headline theorems (needs lake build first)
python3 scripts/check_axioms.py ThreeGap       # only the targets in modules whose name contains "ThreeGap"
```

`scripts/check_axioms.py` asks Lean for `#print axioms` of each headline theorem and fails unless the only axioms are
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. A `sorry`, a new `axiom` or
`native_decide` (which trusts the compiler) would show up there. It prints one line per theorem and ends with
`18 of 18 targets use only propext, Classical.choice, Quot.sound.` Each target starts a Lean process that loads
Mathlib, so the whole run takes a few minutes.

## Experiment in a scratch file

Create a file in the repository root, import the library and ask Lean questions:

```bash
cat > Scratch.lean <<'EOF'
import LatticeSightlines

#check @Visibility.polya_point
#check @ThreeGap.returnTime_mem

-- Trees of squared radius 1/25 at six lattice points block every slope in [0, 1].
example : LatticeSight.coverOK 1 25 0 1
    [⟨1, 0, 1, 5⟩, ⟨4, 1, 3, 10⟩, ⟨3, 1, 2, 5⟩, ⟨2, 1, 3, 5⟩, ⟨3, 2, 3, 4⟩, ⟨1, 1, 1, 1⟩] = true := by
  decide
EOF
lake env lean Scratch.lean
```

Lean prints the two types and nothing else: the `example` is accepted. Delete the file when you are done
(`rm Scratch.lean`), or open it in your editor to see goals and types interactively.

## Use it in your project

There are two ways.

**Copy a file.** Each of `LatticeSightlines/Visibility.lean`, `LatticeSightlines/LatticeSight.lean` and
`LatticeSightlines/ThreeGap.lean` needs only `import Mathlib`, so you can copy it into any project that uses Mathlib.
Keep its five-line header, which carries the licence and the citation. `LatticeSight.lean` also contains a
predicate credited to a third party under the Apache License 2.0: keep [NOTICE](../NOTICE) with it.

**Depend on this repository** with Lake, at a release tag. In your `lakefile.toml`:

```toml
[[require]]
name = "lattice_sightlines"
git = "https://github.com/metavert-io/lean-lattice-sightlines"
rev = "v1.0.0"
```

Then fetch it and Mathlib's prebuilt files, and build:

```bash
lake update lattice_sightlines
lake exe cache get
lake build
```

`lake update` clones this repository, Mathlib and Mathlib's dependencies into `.lake/packages`, and a hook of
Mathlib's usually unpacks Mathlib's prebuilt files right away; `lake exe cache get` then only checks that they are
all there.

In your Lean files:

```lean
import LatticeSightlines              -- everything
import LatticeSightlines.ThreeGap     -- or one module
```

Your project has to use the same Lean and Mathlib versions as this repository: `leanprover/lean4:v4.33.1` in
`lean-toolchain`, and Mathlib `v4.33.1` if you also require Mathlib directly. Other versions may need small fixes,
because Mathlib renames lemmas from time to time.

## Conventions

The three modules were written separately and use different conventions. The most important ones:

| Module | Plane and points | Trees | Lines of sight |
|---|---|---|---|
| `Visibility` | `ℂ`; lattice points `(m, n) ∈ ℤ²` written `⟨m, n⟩` | **open** disks of radius `r` at every nonzero lattice point | rays and circular arcs from the origin, by arc length (`arcPoint φ κ t`) |
| `LatticeSight` | octant coordinates `(a, b) ∈ ℕ²`, `0 ≤ b ≤ a` | **closed** disks of **squared** radius `c` at the points of an orchard `T` | lines `y = t x` with slope `t ∈ [0, 1]` |
| `ThreeGap` | the circle `ℝ/ℤ` through `Int.fract` | none: the target interval `[0, ε]` | the rotation `x ↦ x + α` |

Other things to know:

- `Visibility.B r` is an `ENNReal` (in `[0, ∞]`), so that it is defined before anything is proved about it. Bounds
  are stated as `B r ≤ ENNReal.ofReal (...)`.
- In `LatticeSight`, the squared radius in a certificate is a fraction `cn / cd` of natural numbers, and
  `SlopesBlocked T N c` bounds the **norm** `a² + b²` of the trees by `N` (not their distance). An orchard `T` should
  not contain `(0, 0)`, the observer's own point, which would block every slope.
- In `ThreeGap`, `ra α ε` and `rb α ε` are defined with `Nat.find` and are noncomputable: prove their values with
  `ra_spec` and `rb_spec`, as in [examples.md](examples.md). Returns are counted from `n = 1`.
- Hypotheses come in the order the statements need them: for example `ThreeGap.tendsto_cnt hα c hs hst ht` takes
  the irrationality of `α`, then `c`, then `0 ≤ s`, `s ≤ t` and `t ≤ 1`. Use `#check @name` to see the full
  signature.

## Writing your own results

- **A new orchard.** Define it as a predicate on octant points, `def MyTree (a b : ℕ) : Prop := ...`. To show that
  it blocks every line of sight at some squared radius, find a certificate (see below), check it with `decide`, and
  apply `LatticeSight.slopesBlocked_of_coverOK`; to show that it does not block below some radius, find a rational
  slope that contains none of its trees and use `LatticeSight.escape_le_of_ne` with
  `LatticeSight.le_of_slopesBlocked`. [examples.md](examples.md) has worked examples of both.
- **Finding certificates.** `examples/find_cover.py` searches greedily for a certificate and prints it as Lean code:

  ```bash
  python3 examples/find_cover.py 1 25 26                     # squared radius 1/25, trees of norm <= 26
  python3 examples/find_cover.py 1 10 101 --orchard gauss    # reproduces LatticeSight.gauss_cover_101
  python3 examples/find_cover.py 1 100 200 --maxden 40       # radius 1/10 needs finer breakpoints
  ```

  It knows three orchards (`all`, `gauss`, `primenorm`); for another one, add a line to its `ORCHARDS` table. The
  search is not trusted: Lean's kernel checks whatever it prints. If it reports that it is stuck at some slope, try
  a larger norm bound, a larger `--maxden` (finer breakpoints) or a larger radius; or the slope may really escape
  every tree, which you can then try to prove with `escape_le_of_ne`.
- **Other values of `α` and `ε`.** The three-gap theorems hold for every irrational `α` and `0 < ε < 1`; only the
  values of `a = ra α ε` and `b = rb α ε` depend on them. Bound the first few fractional parts `{kα}` and use
  `ra_spec` and `rb_spec` to pin `a` and `b` down.
- **Headline theorems** you add to the library should also go into the list `TARGETS` of `scripts/check_axioms.py`,
  so that CI checks their axioms (see [CONTRIBUTING.md](../CONTRIBUTING.md)).

## Troubleshooting

- **`lake exe cache get` fails or stops halfway.** Downloads fail now and then; run it again. It only fetches what
  is missing.
- **`lake build` starts compiling thousands of Mathlib files.** The prebuilt files were not downloaded or do not
  match: stop the build, run `lake exe cache get` again, and check that you did not change `lean-toolchain` or
  `lake-manifest.json`. Compiling Mathlib from source takes hours.
- **`unknown module prefix 'LatticeSightlines'`** from `lake env lean`: the library has not been built yet. Run
  `lake build` first, and run the command from the repository root.
- **The first `lake build` is slow.** The first time, Lake reads the build records of all of Mathlib's 8,700 or so
  files before it compiles anything, and every Lean process then loads Mathlib's compiled files (about 6 GB). On
  a fast internal disk that takes seconds; on a USB hard disk or a network drive it can take many minutes, more
  if other programs use the same disk. Keep the project on a fast local disk.
- **Out of memory.** Build one module at a time (`lake build LatticeSightlines.Visibility`, then `LatticeSight`, then
  `ThreeGap`), and close other Lean processes such as editor sessions.
- **A different Lean version in your own project.** See [Use it in your project](#use-it-in-your-project): the
  versions must match, or the code needs porting.

## Continuous integration

`.github/workflows/build.yml` runs on every push and pull request: it installs elan, fetches the Mathlib cache
(with retries), runs `lake build`, fails if the build log mentions `sorry`, and runs `python3 scripts/check_axioms.py`.
A pull request should pass the same steps locally first.
