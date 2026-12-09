/-
Part of lean-lattice-sightlines (https://github.com/metavert-io/lean-lattice-sightlines).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-lattice-sightlines (2026), https://github.com/metavert-io/lean-lattice-sightlines.
-/
import LatticeSightlines.Visibility
import LatticeSightlines.LatticeSight
import LatticeSightlines.ThreeGap

/-!
# lean-lattice-sightlines

Lattice points near lines through the origin. `import LatticeSightlines` brings in all three libraries;
each can also be imported, or copied, on its own (each needs only `import Mathlib`):

* `LatticeSightlines.Visibility`: Pólya's orchard with straight and circular lines of sight.
* `LatticeSightlines.LatticeSight`: rays of rational slope, slope-cover certificates checked by `decide`,
  and the Gaussian-prime orchard as a worked example.
* `LatticeSightlines.ThreeGap`: Slater's three-gap theorem for return times, equidistribution of `nα − c`
  on intervals, and the first-return map.

See `docs/api.md` for a reference of the main declarations and `docs/usage.md` for a usage guide.
-/
