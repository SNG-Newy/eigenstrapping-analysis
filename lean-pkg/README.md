# Eigenstrapping theory in Lean 4

Machine-checked proofs of the results behind eigenstrapping. They accompany our follow-up paper on the theory of eigenstrapping and use the same numbering. The method itself is described in [Koussis et al. (2025)](https://doi.org/10.1162/IMAG.a.71).

The project has no `sorry` (Lean's marker for a missing proof). Every theorem depends only on Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

Eigenstrapping writes a map as a sum of geometric eigenmodes, scales the coefficients by the square root of the eigenvalues, and applies a random rotation within each eigengroup. The central result is:

> The surrogates are exchangeable with the observed map **if and only if** the scaled coefficients of the map are rotationally invariant within each eigengroup. The test is then exact for any statistic, any number of surrogates and any second map.

A map with this property is called *homogeneous*. Normality, a spherical surface and equal eigenvalues within a group are not needed.

| Result in the paper | Lean theorem | File |
|:--|:--|:--|
| Theorem 1: the test is valid for a homogeneous map | `eigenstrapping_exact`, `exact_of_homogeneous`, `exact_random` | `Rotations`, `Exactness` |
| Theorem 1: the false positive rate is exactly α without ties | `size_of_homogeneous` | `Size` |
| Theorem 1, converse: exchangeable only if homogeneous | `eigenstrapping_exchangeable_iff`, `exchangeable_iff_homogeneous` | `Rotations`, `Exactness` |
| Section 2.1: which maps are homogeneous | `homogeneous_iff_rotInvariant`, `gaussian_rotInvariant_iff` | `HomogeneousMaps` |
| Proposition 1: gradient energy is conserved in every group, and total power changes only within bounds | `energy_conserved`, `power_ratio_le`, `power_ratio_ge` | `Rotations`, `Corollaries` |
| Theorem 2: closed form of the null, its mean, variance and characteristic function | `null_law`, `null_mean`, `null_variance`, `null_variance_corr`, `charFun_null`, `charFun_null_bessel` | `Beta`, `Variance`, `Corollaries` |
| Corollary 1: either map can be randomised, and the test is valid if either is homogeneous | `inner_rotate_left`, `same_null`, `either_map_exact`, `corr_same_null`, `corr_either_map_exact`, `either_map_size` | `Rotations`, `Corollaries`, `Size` |
| Theorem 3: variance gap from shared heterogeneity, its bound, and the case of one homogeneous map | `variance_gap`, `variance_gap_sq_le`, `variance_gap_eq_zero` | `Variance` |
| Corollary 2: Bartlett's formula gives the variance of the observed statistic, and the mean variance of the surrogates if either map is homogeneous | `observed_mean_eq_zero`, `bartlett`, `bartlett_gap`, `bartlett_homogeneous`, `bartlett_stationary` | `Bartlett` |
| Theorem 4: the false positive rate has no first-order term in heterogeneity | `second_order_onset`, `onset_isBigO` | `Onset` |
| Section 2.6: size of the eigengroups on spheres of dimension 1, 2 and 3, and the spread of eigenvalues within a group in any dimension | `groupSize_one`, `groupSize_two`, `groupSize_three`, `spread_le` | `Operators` |
| Theorem 5 and equation (2): how truncation widens the null, and the heterogeneity this covers | `truncation_ratio`, `one_le_truncation_ratio`, `truncation_margin`, `truncation_covers` | `Corollaries`, `Variance` |
| Corollary 3: exact in the modes of the map's own operator | `gaussian_homogeneous`, `adapted_modes_exact` | `Rotations` |
| Theorem 6: autocorrelation, shared heterogeneity and association | `mean_decomposition`, `second_decomposition`, `surrogate_decomposition`, `isserlis` | `Association`, `Isserlis` |
| Equation (4): the association that shared heterogeneity can imitate | `association_size`, `confusion` | `Separation` |
| Theorem 7: one pair of maps cannot separate association from shared heterogeneity | `one_pair` | `OnePair` |
| Theorem 8: one homogeneous map is enough | `one_map_enough`, `excess_of_homogeneous` | `Separation` |
| Proposition 2: ỹᵀz̃ is the locally most powerful statistic | `locally_most_powerful`, `power_hasDerivAt`, `logLik_hasDerivAt`, `null_corr_sq` | `Power` |
| Theorem 9: what replicates identify, and re-pairing is exact | `replicate_mean`, `replicate_second`, `replicates_exact` | `Separation`, `Exactness` |
| Equation (5): how much shared heterogeneity a result can withstand | `robust_iff` | `Separation` |
| Section 2.9: a conformal metric changes only the mass, and overall scale has no effect | `stiffness_conformal`, `stiffness_scale`, `mass_scale`, `resample_scale` | `Operators` |
| Corollary 4: exact, or closer to exact, in the modes of another metric | `metric_modes_exact`, `metric_modes_gap` | `Corollaries` |
| Theorem 10: a metric cannot change the spectral exponent from place to place | `hasExponent_symbol`, `spectral_exponent_unique` | `Operators` |
| Proposition 3: amplitude adjustment | `remap_exact`, `remap_perm`, `remap_moments` | `Corollaries` |
| Section 2.10: the rescaling exponent | `rescaling_exponent`, `rescaling_exponent_iff` | `Operators` |
| Proposition 4: which covariance a surrogate method must reproduce | `surrogate_gap`, `surrogate_gap_eq_zero_iff` | `Comparison` |
| Corollary 5: the homogeneity test | `exact_of_homogeneous'` | `Exactness` |
| Proposition 5: rejection averages at most α over the rotated versions of any map | `average_power_le` | `Exactness` |
| Gate: an extra condition for rejection never raises the false positive rate | `gate` | `Exactness` |
| Theorem 11: the largest p-value is valid if any one model is right | `max_exact`, `max_exact_family` | `Exactness`, `Corollaries` |
| Theorem 12: the largest p-value over the models that the map does not reject is valid | `unknown_model_valid`, `unknown_model_eigenstrapping`, `pStar_valid`, `pStar_max_valid` | `FittedTest` |
| Proposition 6: randomising subjects | `sign_flip_exact`, `mean_moment`, `flip_moment`, `subject_flip_limit` | `Comparison` |
| Theorem A1 and equation (A4): variance gap when the model is fitted to the map | `fitted_gap`, `fixed_gap`, `corr_ratio`, `white_ratio` | `FittedMoments` |
| Theorem A2: surrogates from a fitted model are exchangeable with the map only if the fit is always right | `right_of_exchangeable`, `right_of_exchangeable_joint`, `constant_on_rotations` | `FittedExchange` |
| Theorem A3 and equations (A8) and (A9): error of the test with a fitted model | `fitted_error`, `first_identity`, `second_identity`, `mirror_error` | `FittedExpansion` |
| Corollary A1: the leading error is zero if the second map is homogeneous and rotation keeps the norm of the map | `beta_flat`, `fitted_error_flat` | `FittedExpansion` |
| Corollary A2: a model fitted to another map | `external_error` | `FittedExpansion` |

## What is taken as given

Three results use a classical fact that is cited, not proved here:

- **Spread within a group (`spread_le`).** Weyl's law with its remainder (Hörmander, 1968) is a hypothesis of the theorem.
- **Theorem 10.** The proof is for the principal symbol of the covariance operator. That the symbol gives the local spectrum to leading order is a classical result (Strichartz, 1972).
- **Eigengroup sizes.** `groupSize` is defined by the formula in the paper. That it is the dimension of the eigenspace on the sphere is a classical fact.

Some theorems have conditions worth knowing:

- **Exact size (`size_of_homogeneous`, `either_map_size`)** needs α(M + 1) to be an integer and ties to have probability zero.
- **Theorem 4 (`second_order_onset`)** needs at least one group with two or more modes. If every group has one mode, the rotations are sign flips, two surrogates can be identical, and the false positive rate at homogeneity can be below α.
- **Theorem A2 (`right_of_exchangeable`)** needs a Gaussian map in which every group has nonzero scaled coefficients, and a fit that does not change when the map is rescaled.
- **Theorem A3 (`fitted_error`)** assumes that the probability of rejection, given the map, has three derivatives in the parameters with one bound for all maps (the structure `Family`). It bounds the error for a fixed number of parameters.

The finite element discretisation in Section 2.9, equation (7), the approximations (A10) and (A11) and the simulations are outside the scope of these proofs.

A successful build shows that the stated theorems follow from their assumptions. It does not show that a given brain map meets those assumptions. That is an empirical question, which `SurfaceEigenstrapping.homogeneity_test` in the [Python package](https://github.com/SNG-Newy/eigenstrapping) is there to help with.

## Building

You need [elan](https://github.com/leanprover/elan), the Lean version manager, and several GB of disk space for [Mathlib](https://github.com/leanprover-community/mathlib4). From this folder:

```bash
lake update              # fetch Mathlib v4.37.1 and its dependencies
lake exe cache get       # download compiled Mathlib files
lake build               # check every proof
lake env lean Axioms.lean  # list the axioms each theorem uses
```

The build succeeds if `lake build` finishes without errors.

## Files

Foundations:

- `Exactness.lean`: exchangeability, rank tests and combined p-values, for any compact group acting on maps
- `Rotations.lean`: the resampling step itself, with Haar rotations within eigengroups (±1 for groups with one mode)
- `HomogeneousMaps.lean`: what homogeneity means for the covariance
- `Size.lean`: when the false positive rate equals α
- `Corollaries.lean`: consequences for power, truncation, metrics, amplitude adjustment and combined p-values

The null distribution:

- `Variance.lean`: variance of the null, shared heterogeneity and truncation
- `Bartlett.lean`: Bartlett's formula, as a sum over pairs of locations
- `Beta.lean`: the null in closed form

Association and heterogeneity:

- `Isserlis.lean`: fourth moments of a Gaussian vector
- `Association.lean`: the three parts of the second moment
- `OnePair.lean`: what a single pair of maps cannot show
- `Separation.lean`: what one homogeneous map, or replicates, can show
- `Comparison.lean`: other surrogate methods, and randomising subjects

Near homogeneity and near independence:

- `GaussianFamily.lean`: expectations as analytic functions of the covariance
- `Division.lean`: division of an analytic function by a coordinate
- `Onset.lean`: Theorem 4
- `Power.lean`: Proposition 2

Operators:

- `Operators.lean`: metrics, exponents and group sizes

Parameters fitted to the map:

- `FittedTest.lean`: Theorem 12, a valid test when the model is not known
- `FittedMoments.lean`: Theorem A1, the variance gap
- `FittedExchange.lean`: Theorem A2, when the surrogates are exchangeable with the map
- `FittedExpansion.lean`: Theorem A3, the size of the error

These are in `EigenstrappingTheory/`. In the main folder:

- `Axioms.lean`: prints the axioms used

## Licence

Everything in this folder is licensed under [CC BY-NC 4.0](LICENSE).
