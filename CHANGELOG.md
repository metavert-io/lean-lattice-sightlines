# Changelog

All notable changes to this project are listed here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow
[Semantic Versioning](https://semver.org/).

<!-- TODO(release-day): replace TODO(release-day) in the heading below with the date of the GitHub release. -->

## [1.0.0] - TODO(release-day)

First public release. Pinned to Lean `v4.33.1` and Mathlib `v4.33.1`.

### Added

- `LatticeSightlines.Visibility`: Pólya's orchard with straight and circular lines of sight. Arcs of constant
  curvature (`arcPoint`), visibility (`InTree`, `IsVisible`, `B`); a quantitative Pólya lemma (`polya_point`: every
  ray passes within `r/3` of a lattice point at distance at most `11/r` along the ray); nearly straight arcs are
  blocked (`arc_hits`); nothing farther than `1000/r³` is visible along any arc (`visible_norm_le`, `B_le`,
  `final`).
- `LatticeSightlines.LatticeSight`: rays of rational slope. Blocking is convex in the slope (`piece`); lattice points
  off the line of slope `p/q` are at squared distance at least `1/(p² + q²)` (`escape_of_ne`, `escape_le_of_ne`);
  the octant reduction (`octant_le`); slope-cover certificates checked by `decide` (`Piece`, `coverOK`,
  `coverOK_sound`, `SlopesBlocked`, `slopesBlocked_of_coverOK`, `le_of_slopesBlocked`); worked example: the
  Gaussian-prime orchard is blocked at squared radius `1/10` and never below (`gauss_blocked_101`,
  `gauss_escape_third`).
- `LatticeSightlines.ThreeGap`: Slater's three-gap theorem for return times (`returnTime_mem`, `spacing_mem`,
  `spacings_encard_le`), the bounded variance of the gaps (`variance_le`), an elementary proof that `nα − c` is
  equidistributed on intervals (`tendsto_cnt`), and the first-return time as a function of the start (`ret`,
  `ret_spec`).
- Examples: `examples/Quickstart.lean` (one use of each library), `examples/WorkedExamples.lean` (Pólya's orchard
  at radius `1/10`, certificates for orchards of your own, the three gaps `2`, `3`, `5` of `n √2` for `[0, 1/3]`),
  and `examples/find_cover.py` (a greedy search for slope-cover certificates that prints Lean code).
- Documentation: `README.md`, a usage guide (`docs/usage.md`), an API reference (`docs/api.md`), the worked
  examples explained (`docs/examples.md`), `CONTRIBUTING.md`, and docstrings for every module and headline theorem.
- Checks: `scripts/check_axioms.py` (the axioms of the 18 headline theorems) and a CI workflow that builds
  everything, rejects `sorry` and runs the axiom check.
- Metadata and licences: `CITATION.cff`, `.zenodo.json`, `LICENSE` (MIT), `LICENSE-docs.md` (CC BY 4.0), `NOTICE`
  and `LICENSES/Apache-2.0.txt` for the credited third-party predicate `GaussTree`.

[1.0.0]: https://github.com/metavert-io/lean-lattice-sightlines/releases/tag/v1.0.0
