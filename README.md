# Jaume Salom Cerdà · Analysis and computation

Open index.html offline for the portfolio. The source files are independent of the page.

## Lean 4

With elan installed, run these commands from the project root.

```sh
lake update
lake exe cache get
lake build Proofs
lake env lean Audit.lean
```

The three modules and their combined import were compiled directly with Lean 4.24.0 and Mathlib v4.24.0. The output of Audit.lean is in audit.txt. The Lake setup above is provided for a fresh checkout.

- Calculus derives an integral using the fundamental theorem of calculus in Mathlib.
- Divergence specializes Mathlib's planar divergence theorem to a differentiable field with continuous divergence. For outward flux take a ≤ b and c ≤ d. The interval integrals handle reversed endpoints with signs.
- Riemann uses the Riemann filter on a one-dimensional box. It proves sufficiency under boundedness and almost-everywhere continuity, then derives the continuous case. A separate proof establishes the Darboux gap equivalence assuming cross-bounds and common refinement. It does not construct partitions or formalize the converse of Lebesgue's criterion.

## MATLAB

Open Matlab and run `run_examples`. GNU Octave 9.4.0 was used for the tests in results.txt. No additional toolboxes are required. The Simpson example uses an even number of panels and vectorized functions. RK4 assumes a scalar state. Spectral retention measures the fraction of selected frequency positions, not the size of an encoded file.

## Credits

The FFT example adapts the row and column decomposition in the group project *Compressió d’Imatges mitjançant la Transformada Ràpida de Fourier 2D*, Jaume Salom, Toni Juan and Biel Barceló (2026). The new implementation uses built-in one-dimensional FFTs and a synthetic test image. The other examples were prepared for this portfolio. Code and presentation were developed with AI assistance.
