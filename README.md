# Preprints by Shen Shuhe

Shen Shuhe, Southern University of Science and Technology, Shenzhen, China.

This repository holds six research preprints. Each folder has the LaTeX source, the compiled PDF and any supporting code. **These are preprints. They have not been peer reviewed.**

## Papers

| Folder | Title | Supporting material |
|---|---|---|
| [`wigner-husimi-inequality`](wigner-husimi-inequality) | On a Wigner–Husimi inequality: one-mode bounds and multimode counterexamples ([PDF](wigner-husimi-inequality/main.pdf)) | Lean 4 development (99 modules); exact-arithmetic Python certificates |
| [`ising-finite-cell-aliasing`](ising-finite-cell-aliasing) | Finite-cell aliasing and torque transfer in learned lattice energies ([PDF](ising-finite-cell-aliasing/main.pdf), [supplement](ising-finite-cell-aliasing/supplement.pdf)) | none |
| [`gryc-kemp-duality`](gryc-kemp-duality) | A polynomial counterexample and the growth of Segal–Bargmann duality constants ([PDF](gryc-kemp-duality/paper.pdf)) | Lean 4 (8 files); exact rational check |
| [`abrikosov-local-crystallization`](abrikosov-local-crystallization) | Local crystallization in the planar Abrikosov problem ([PDF](abrikosov-local-crystallization/paper.pdf)), with two companion papers: A linear energy-defect estimate for local Abrikosov crystallization ([PDF](abrikosov-local-crystallization/quantitative.pdf)) and Bulk crystallization for the full Gross–Pitaevskii and variable-field Ginzburg–Landau models ([PDF](abrikosov-local-crystallization/applications.pdf)) | Lean 4 (2 files); Python checks |
| [`multicomponent-abrikosov`](multicomponent-abrikosov) | The multicomponent Abrikosov minimum and rigidity of triangular theta states ([PDF](multicomponent-abrikosov/paper.pdf)) | Lean 4 (1 file); Python check |
| [`critical-spherical-riesz`](critical-spherical-riesz) | Critical Riesz energy and microscopic crystals on spheres ([PDF](critical-spherical-riesz/paper.pdf)) | Lean 4 (1 file); Python check |

## Results from other work

Some results here depend on theorems from other papers. The papers cite them.

- The planar results use the sharp Gaussian minorant from the preprint *An atomic certificate for triangular-lattice universal optimality* (OpenAI, 2026). This covers the three Abrikosov papers, the multicomponent Abrikosov paper and the two-sphere case of the Riesz paper. These results hold only if that preprint is correct.
- The Abrikosov papers and the multicomponent paper use results of Di Fratta and Slastikov, including their free-cell energy limit.
- The Riesz paper's results in dimensions 8 and 24 use the universal optimality theorem of Cohn, Kumar, Miller, Radchenko and Viazovska.

## Machine-checked parts

Lean formalizations cover only part of each paper. Each paper says which statements are formalized. Everything else is proved on paper.

All Lean code here pins Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Verification was run on a Slurm compute cluster with the same versions. It compiled each file and printed the axioms of its main theorems. For every file marked passed below, the axioms were only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`. It then replayed the compiled declarations in the Lean kernel with `leanchecker`.

### wigner-husimi-inequality

**Pending.** The kernel replay of the exact Lean source in [`anc/lean`](wigner-husimi-inequality/anc/lean) on the compute cluster has not been done yet. This README will be updated with the result. Section 10 of the paper says which results are formalized. [`anc/README.md`](wigner-husimi-inequality/anc/README.md) explains how to build the code and run the certificate scripts.

### gryc-kemp-duality

The Lean files check the polynomial counterexample `GKCounterexample.counterexample` and its inputs: Gaussian moment formulas, the exact moment data, the norm conversion and the Gaussian rescaling of the 4/3-norm. They also check the scalar comparisons used for the theta bounds. They ran in Slurm job 1750768 over five rounds. Each round succeeded except round 6, which stopped on a draft of `GKCounterexample.lean`. Round 7 rechecked the corrected file. The job was then cancelled, which is why Slurm records its final state as CANCELLED.

| File | Result |
|---|---|
| `GKExactData.lean`, `GKNormBridge.lean`, `ThetaDualConstants.lean` | compiled, kernel replay passed (round 3) |
| `GKWeightedHolder.lean` | compiled, kernel replay passed (round 4) |
| `WignerComplexGaussianMoments.lean`, `GagatsosFockGaussianMoments.lean` | compiled, kernel replay passed (round 5) |
| `GKPolynomialMoments.lean` | compiled with the standard axioms only (round 6). It was not replayed separately because that round stopped on the draft file. |
| `GKCounterexample.lean` | compiled, kernel replay passed (round 7) |

### abrikosov-local-crystallization

The Lean files cover these finite identities. `FiniteWeights.lean` covers the cyclic Weyl transform. `Hirota.lean` covers the fourth complex derivative of the symmetric two-point product and the magnetic covariance. Away from zeros, it also covers the differential identity for −(F′/F)′ and the first-integral derivative. The spectral interpolation, orbit estimates and scale comparisons are proved on paper.

| File | Result |
|---|---|
| `FiniteWeights.lean` | compiled, kernel replay passed (job 1751021, COMPLETED, exit code 0:0) |
| `Hirota.lean` | compiled, kernel replay passed (job 1751459, COMPLETED, exit code 0:0) |

### multicomponent-abrikosov

`FiniteWeights.lean` is the same file as in the previous folder. For the cyclic group (ℤ/N)², it checks both directions of the finite operator transform and both matrix-trace formulas. It also checks the origin inequality A₀ ≤ rB₀ for every positive integer N. It passed kernel replay in job 1751021 (COMPLETED, exit code 0:0).

### critical-spherical-riesz

`CriticalGaussian.lean` covers the finite Gaussian subtraction for the ordered inverse-square chord energy on the unit two-sphere. It includes the counterterm, the Mellin identity, the uniform chord integral and the Fatou transfer step under stated hypotheses. The limiting and classification theorems are proved on paper. The file passed kernel replay in job 1751693 (COMPLETED, exit code 0:0).

### SHA-256 of the verified Lean sources

The hashes match the files in this repository. To check them, run `shasum -a 256 -c` on the list below from the repository root.

```
2d7e6c08d044379be165eca666ee5c110aba91136c519412c067b60ce2f213c7  gryc-kemp-duality/lean/GKCounterexample.lean
b24120cc31c2bc41dfdc64fac761902844834fdb0f8021d88fcb3f648604d9d6  gryc-kemp-duality/lean/GKExactData.lean
895f51b226b8f8d6ca53aa082da7d9bf9d6f3f3140f90edf1df3290b84804ed7  gryc-kemp-duality/lean/GKNormBridge.lean
8d3699ac550218f6a6eccb4130468d5d293b35818ac53e2e51962638f6ec5f07  gryc-kemp-duality/lean/GKPolynomialMoments.lean
dfb769264be04b51c40961b2724bafbd7f7d2f11c19caed6dced3999c0a36777  gryc-kemp-duality/lean/GKWeightedHolder.lean
f71b8cd1c76eb326658dfb300aac65ba1afff7f6c5d4c2083e0bb7e21d083265  gryc-kemp-duality/lean/GagatsosFockGaussianMoments.lean
54e81bcb15a5eda2a6bcc5250388f16c98d4b7c819af55795e12c3ea2302a7c3  gryc-kemp-duality/lean/ThetaDualConstants.lean
e38825d95f856ec0ea58559ff30e83081b29246bef572ce25cc5a0262dbe77a5  gryc-kemp-duality/lean/WignerComplexGaussianMoments.lean
7526a1b2e7a9a4e7ddf090c2a1748b705c4ac0eea17cf14a44fb9b095fbe9b75  abrikosov-local-crystallization/lean/FiniteWeights.lean
adb2a39af5bd2466b9c7ade5b172c8654b71eccc88d41fa3fb1fd5b44266ba1f  abrikosov-local-crystallization/lean/Hirota.lean
7526a1b2e7a9a4e7ddf090c2a1748b705c4ac0eea17cf14a44fb9b095fbe9b75  multicomponent-abrikosov/lean/FiniteWeights.lean
5d15108c35e0fe68be0313ccc60573be7a18fda6f7cd9e70f3caf8dda4b87998  critical-spherical-riesz/lean/CriticalGaussian.lean
```

## Building

**Papers.** Run `latexmk -pdf <file>.tex` in the paper's folder. The PDFs here were built with TeX Live 2025. The Ising paper uses REVTeX 4.2 and ships its bibliography as `.bbl` files with no `.bib`. Build it with `latexmk -pdf -bibtex- main.tex` and `latexmk -pdf -bibtex- supplement.tex`.

**Python checks.** Run `python3 <script>.py` in the script's folder. The scripts use only the Python standard library.

**Lean.** Install [elan](https://github.com/leanprover/elan). Then run `./replay.sh` in a `lean/` folder. The script downloads prebuilt Mathlib files with `lake exe cache get`, builds the Lean files and replays them with `leanchecker`.

The Wigner–Husimi development has no `replay.sh`. Its steps are in [`anc/README.md`](wigner-husimi-inequality/anc/README.md). The Mathlib files need several GB of disk space.

## Use of AI

All six papers were developed with extensive assistance from AI systems. Each paper says so in its acknowledgements. The author takes full responsibility for the content.

## License

- Papers are licensed under [CC BY 4.0](LICENSE). This covers the LaTeX sources, PDFs, figures and documentation.
- Code is licensed under the [MIT License](LICENSE-CODE). This covers the Python scripts and the Lean sources with their build files.

To cite a paper, give the author, the title and this repository's URL.
