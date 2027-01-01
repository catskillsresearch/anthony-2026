# Provenance: `vendor/formal_papers_zaslavsky`

This directory contains a frozen, minimal local copy of Zaslavsky's hyperplane-arrangement region-counting theorem and its exact transitive dependency cone, vendored as a local Lake path dependency (zero unused files).

## Upstream Sources

1. **Google DeepMind `formal-papers` (PaperLib)**
   - Repository: https://github.com/google-deepmind/formal-papers
   - Commit: `8391c739c56881e15eedc60678b787bd7d558f9f`
   - Upstream Lean / Mathlib: `leanprover/lean4:v4.37.0`
   - License: Apache License 2.0 (see `LICENSE`)
   - Authors: The PaperLib contributors (formalizing Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements via levels of regions*, arXiv:2411.03756, 2024)
   - Vendored files (6):
     - `PaperLib/AlgebraicGeometry/ProjectiveSpace/DecomposableArrangements/Flats.lean`
     - `PaperLib/Geometry/HyperplaneArrangement/Basic.lean`
     - `PaperLib/Geometry/HyperplaneArrangement/CharacteristicPolynomial.lean`
     - `PaperLib/Geometry/HyperplaneArrangement/AffineArrangement.lean`
     - `PaperLib/Geometry/HyperplaneArrangement/SubsetLevel.lean`
     - `PaperLib/Geometry/HyperplaneArrangement/Zaslavsky.lean`

2. **TauCetiProject `TauCeti`**
   - Repository: https://github.com/TauCetiProject/TauCeti
   - Tag / Commit: `v4.37.0` (`8da081f38942c3b2b4930ac863f772106d6ef9d8`)
   - Upstream Lean / Mathlib: `leanprover/lean4:v4.37.0`
   - License: Apache License 2.0
   - Authors: The TauCeti contributors
   - Vendored files (2, required by `CharacteristicPolynomial.lean`):
     - `TauCeti/Combinatorics/Enumerative/IncidenceAlgebra.lean`
     - `TauCeti/Order/Interval/Finset/Basic.lean`

## Modifications

- Packaged into a standalone local Lake package (`lakefile.toml`) targeting Mathlib `v4.37.1`.
- Source files are unmodified from the upstream commits listed above (unless any `v4.37.1` compatibility adjustments are explicitly documented below).
