# Contributing

Issues and pull requests are welcome: mistakes in statements or docstrings, sharper constants, new orchards and
certificates, more of the three-gap story, ports to newer versions of Lean and Mathlib, and better documentation.
If you know of earlier formalizations of these results, please open an issue so that we can credit them.

## Build and test

You need [elan](https://github.com/leanprover/elan) and git; Python 3 for the scripts. From the repository root:

```bash
lake exe cache get               # Mathlib and its prebuilt files
lake build                       # the three libraries and both example files
python3 scripts/check_axioms.py  # axioms of the headline theorems: only propext, Classical.choice, Quot.sound
```

CI (`.github/workflows/build.yml`) runs the same steps on every push and pull request, and also fails if the build
log mentions `sorry`. Please run them locally before you open a pull request. If memory is tight, build one module
at a time (`lake build LatticeSightlines.Visibility` and so on). If you change `examples/find_cover.py`, run it on the
examples in [docs/examples.md](docs/examples.md) and check what it prints with `lake env lean`.

## Rules for proofs

- No `sorry`, no new `axiom`, no `native_decide` (it trusts the compiler); `decide` is fine.
- Each library file imports only `Mathlib`, so that it can be copied into another project on its own.
- Do not change a statement that is already released without saying so in the pull request and in
  [CHANGELOG.md](CHANGELOG.md): other projects may depend on it.
- New headline theorems go into the list `TARGETS` of `scripts/check_axioms.py`, so that CI prints and checks their
  axioms.

## Style

- Follow [Mathlib's style](https://leanprover-community.github.io/contribute/style.html) and
  [naming conventions](https://leanprover-community.github.io/contribute/naming.html) where it is practical:
  `theorem` and `lemma` names in `snake_case`, definitions and structures in `UpperCamelCase`, short lines. The
  existing code follows them only loosely (some of its lines are longer than Mathlib's 100 characters); you do not
  need to restyle code you are not changing.
- Every file starts with the five-line header (project, licence, citation) and a module docstring (`/-! ... -/`) that
  lists its main results. Every headline theorem gets a docstring (`/-- ... -/`) that says in words what it states.
- Keep the build free of new warnings in the files you touch.
- Documentation goes into `README.md` and `docs/`; update [docs/api.md](docs/api.md) when you add or rename a main
  declaration, and add a line to [CHANGELOG.md](CHANGELOG.md).

## Licence of contributions

By contributing you agree that your code and Lean files are released under the MIT License ([LICENSE](LICENSE)) and
your documentation under CC BY 4.0 ([LICENSE-docs.md](LICENSE-docs.md)), like the rest of the repository. If you add
material written by someone else, keep its licence and credit it in [NOTICE](NOTICE).
