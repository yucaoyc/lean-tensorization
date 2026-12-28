# Tensorization in Lean

Lean 4 formalization of main results from papers [1, 2]. It provides supporting evidence only; the papers [1, 2] do not depend on this library. This library was developed with AI assistance.

## Theorem locator

The selected targets are proved for nonempty finite products where applicable:

| Paper result | Lean declaration(s) | Source file |
|---|---|---|
| Proposition 2 of [1] | `Tensorization.Counterexamples.kappa0_tensorization_counterexample` | [`Counterexamples/Kappa0.lean`](Tensorization/Counterexamples/Kappa0.lean) |
| Corollary 3 of [1] | `Tensorization.Counterexamples.meanAlpha_tensorization_counterexample_near_zero` | [`Counterexamples/MeanAlpha.lean`](Tensorization/Counterexamples/MeanAlpha.lean) |
| Theorem 1 of [2], case (i) | `Tensorization.chisqHalf_tensorization_finite` | [`ChiSquare/FiniteProduct.lean`](Tensorization/ChiSquare/FiniteProduct.lean) |
| Theorem 1 of [2], case (ii) | `Tensorization.chisqQC_tensorization_finite` | [`ChiSquare/FiniteProduct.lean`](Tensorization/ChiSquare/FiniteProduct.lean) |
| Proposition 4 of [1] | `Tensorization.RelativeEntropy.PropKL` and `Tensorization.RelativeEntropy.prop_kl` | [`RelativeEntropy/Counterexample.lean`](Tensorization/RelativeEntropy/Counterexample.lean) |
| Hastings existence used in Proposition 4, through [3, 4] | `Tensorization.External.Hastings.hastings_nonadditivity` | [`External/Hastings.lean`](Tensorization/External/Hastings.lean) |

All closed main results use only the standard logical axioms `propext`, `Classical.choice`, and `Quot.sound`.

The closed Lean theorem for Proposition 4 has no paper-specific external assumption. Verification covers the selected targets, not every claim in the papers.

## Build and audit

Lean and Mathlib are pinned to `v4.36.0`.

```bash
lake build
lake env lean Tensorization/Audit.lean
```

The audit prints axiom dependencies. No `sorry`, `admit`, `native_decide`, `unsafe`, or new axioms are used.

## References

1. Yu Cao, **Counterexamples to the Tensorization Property of Strong Data Processing Inequalities for Quantum Divergences**, [arXiv:2608.13204v2](https://arxiv.org/abs/2608.13204v2).
2. Yu Cao and Jianfeng Lu, **Tensorization of the strong data processing inequality for quantum chi-square divergences**, [arXiv:1904.06562v2](https://arxiv.org/abs/1904.06562v2), Quantum 3, 199 (2019), [DOI:10.22331/q-2019-10-28-199](https://doi.org/10.22331/q-2019-10-28-199).
3. M. B. Hastings, **Superadditivity of communication capacity using entangled inputs**, [arXiv:0809.3972](https://arxiv.org/abs/0809.3972), Nature Physics 5, 255–257 (2009), [DOI:10.1038/nphys1224](https://doi.org/10.1038/nphys1224).
4. Motohisa Fukuda, Christopher King, and David Moser, **Comments on Hastings' Additivity Counterexamples**, [arXiv:0905.3697](https://arxiv.org/abs/0905.3697), Communications in Mathematical Physics 296, 111–143 (2010), [DOI:10.1007/s00220-010-0996-9](https://doi.org/10.1007/s00220-010-0996-9).
5. Frank Hansen, **The fast track to Löwner's theorem**, [arXiv:1112.0098](https://arxiv.org/abs/1112.0098), Linear Algebra and its Applications 438(11), 4557–4571 (2013), [DOI:10.1016/j.laa.2013.01.022](https://doi.org/10.1016/j.laa.2013.01.022).

## License

This project is released under the Apache License, Version 2.0. See [LICENSE](LICENSE).
