# Predicting the Gauss circle error at prime-scaled radii

This repository contains the Lean proofs of Theorems 1 and 3 and Corollary 2 of Marcin Bartosiak’s December 2026 manuscript. The same prime `p ≡ 3 (mod 4)` determines every radius in a sample. Each reading counts integer lattice points in a closed disk, subtracts its area and divides by the square root of its radius.

| Paper result | What the nine Palomar declarations check |
| --- | --- |
| Theorem 1 | In the limiting law the centered scale-two reading multiplied by 2^(−3/4) is the conditional mean of the centered scale-one reading. The residual is conditionally symmetric given scale two and any fixed finite list of additional even scales. The excess loss of each square-integrable predictor is its squared L² distance from the conditional mean. The fractional reduction in variance is strictly between 0.5129526 and 0.5129530. |
| Corollary 2 | For the actual primes through T, the baseline and fixed affine mean-square losses converge to their respective model risks. The empirical fractional reduction converges and eventually lies in the same strict interval. |
| Theorem 3 | Group scales by the product of primes congruent to 3 modulo 4 that divide each scale to odd order. Distinct groups are mutually independent in the limit. Distinct coordinates within a group have positive covariance. For each fixed finite family of distinct positive scales, the empirical and limiting joint probabilities differ by O((log log T)^(−1/8)) uniformly over rectangles, including open, closed and unbounded faces. |

The squarefree phase construction connects two questions about lattice-point discrepancies. Matching phases determine which scales can be correlated. A half-period shift leaves the even readings fixed and reverses the residual, which identifies the optimal predictor. Passing to the prime sample requires a mean-square tail bound for the actual disk counts. The rectangle estimate also controls the joint Fourier sums and the probability near each face.

[Challenge.lean](Challenge.lean) defines the model and all nine statements using Mathlib. [PalomarModel.lean](PalomarModel.lean) repeats those concrete definitions for the proof side so readers can audit the Challenge on its own. [Solution.lean](Solution.lean) connects them to the proofs in [CommonPrime](CommonPrime/). [formalization.yaml](formalization.yaml) records the mathematical sources, AI contributions, review and scope. The common-prime sampling and prediction claims are those of the cited manuscript. Their literature priority is undetermined.

## Verify the proofs

From the repository root, with elan and Git installed, run the following commands. The first command retrieves the Mathlib cache for the committed manifest.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The Challenge contains nine intentional proof holes. The Solution and its proof modules contain none. [AXIOMS.txt](AXIOMS.txt) records the expected 255 project audit reports. On Linux with Bubblewrap installed, run `lake comparator` to compare the Challenge and Solution. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

The proof repository uses the [Apache License 2.0](LICENSE).
