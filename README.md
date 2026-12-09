# Absence of excited states for the Fröhlich polaron

A Lean 4 / Mathlib formalization of the absence of excited bound states at weak
coupling, for the Fröhlich fiber Hamiltonians with total momentum
$\lVert P\rVert\leq 1/4$.

The mathematical arguments are based on

> D. Mitrouskas, *Absence of Excited Bound States for All Fibers of the Fröhlich Polaron at Weak Coupling*, [arXiv:2611.09586](https://arxiv.org/abs/2611.09586).

> R. Seiringer, *Absence of excited eigenvalues for Fröhlich type polaron models at weak coupling*, [arXiv:2210.17123](https://arxiv.org/abs/2210.17123), J. Spectr. Theory **13** (2023), 1045–1055.

The repository is self-contained. The definition of the fiber Hamiltonians and some mathematical background is imported from the repository [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary). The additional Feshbach–Schur theory, pull-through identities, kernel estimates and spectral argument are established in [`WeakCoupling/`](WeakCoupling).

## Main theorem

We comnsider the Fröhlich fiber Hamiltonian for $P\in \mathbb R^3$

$$
H_g(P)=(P-P_f)^2+N+\phi(v_g),
\qquad v_g(k)=\frac{g}{\lVert k\rVert}, \qquad g\in \mathbb R,
\qquad E_g(P)=\inf\sigma(H_g(P)).
$$

The operator is defined in terms of its quadratic form, see
[`Froehlich.Signed.Fiber.hamiltonian`](Froehlich/Coupling/Fiber.lean). 

In [`WeakCoupling.absence`](WeakCoupling/Main.lean), we prove the following theorem: <br>

(1) There exists $g_0>0$ such that, for every $g\in\mathbb R$ and $P\in\mathbb R^3$ satisfying
$|g|<g_0$ and $\lVert P\rVert\leq 1/4$, the spectrum satisfies

$$
\sigma(H_g(P))\cap(-\infty,E_g(0)+1)=\{E_g(P)\},
$$

(2) There is a nonzero $\psi\in D(H_g(P))$ with $H_g(P)\psi=E_g(P)\psi$.

We note that the present formalization does **not** establish:

   - Simplicity of the ground-state eigenvalue
   - Identification of the essential spectrum with $[E_g(0)+1,\infty)$
   - The all-momentum statement of Corollary 1.2 in [arXiv:2611.09586](https://arxiv.org/abs/2611.09586)
   - The general class of Fröhlich-type models covered by Seiringer's paper

The declaration [`WeakCoupling.absence`](WeakCoupling/Main.lean) displays the complete statement directly. Its spectral notions
are [`realSpectrum`](MathPhys/Analysis/Spectral/Basic.lean),
[`groundEnergy`](MathPhys/Analysis/Spectral/GroundEnergy.lean) and
[`HasEigenvalue`](MathPhys/Analysis/Spectral/Eigenvalues.lean).

## Main steps of the proof

| Result | Source |
| --- | --- |
| **Ground-state construction.**<br> A scalar Schur function has a unique low-energy zero. Its reconstructed vector belongs to the Hamiltonian domain and is a ground-state eigenvector. | [`GroundState.ground_state`](WeakCoupling/GroundState/Construction.lean) |
| **Feshbach–Schur reduction.** Eliminating the vacuum and sectors with at least two phonons gives a one-phonon operator. Nonnegativity at threshold yields a resolvent of the full fiber Hamiltonian in the near-threshold interval. | [`Feshbach.resolvent_of_nonnegative`](WeakCoupling/Feshbach/Resolvent.lean) |
| **Kernel representation and estimates.** Pull-through identities and ultraviolet limits give an integral formula for the threshold form, with uniform regularity and cancellation estimates. | [Kernel formula](WeakCoupling/Kernel/Construction/Formula.lean), [cancellation bounds](WeakCoupling/Kernel/Cancellation/Bounds.lean) |
| **Zero-momentum identity.** The ground-state equation and infrared nonintegrability force an exact saturation identity for the inverse response. | [`GroundSource.Saturation.saturation`](WeakCoupling/GroundSource/Saturation/ExactIdentity.lean) |
| **Threshold positivity.** Estimates for a weighted integral equation, together with the zero-momentum identity, prove nonnegativity uniformly on the closed momentum ball at sufficiently small coupling. | [`Threshold.Positivity.nonnegative`](WeakCoupling/Threshold/Positivity/Uniform.lean) |
| **Spectral conclusion.** The low-energy and near-threshold intervals cover every spectral parameter below $E_g(0)+1$. The free case completes the statement for all sufficiently small signed couplings. | [`Spectrum.absence_nonzero`](WeakCoupling/Spectrum/Interacting.lean), [`Spectrum.Free.absence`](WeakCoupling/Spectrum/Free/Basic.lean), [`absence`](WeakCoupling/Main.lean) |

## Source structure

The included library and the paper have separate import layers.

| Layer | Content |
| --- | --- |
| [`MathPhys/Analysis/`](MathPhys/Analysis) | Operator theory, spectra, quadratic forms and their associated operators. |
| [`MathPhys/QFT/`](MathPhys/QFT) | Bosonic Fock space, fields, number and momentum operators. |
| [`Froehlich/`](Froehlich) | Full and fiber Hamiltonians, domains, cutoff limits, unitary transformations and coupling conventions. |
| [`WeakCoupling/`](WeakCoupling) | Analysis and model estimates used in the absence theorem. |

<details>
<summary>Paper modules</summary>

| Modules | Mathematical content |
| --- | --- |
| [Analysis](WeakCoupling/Analysis) | Additional form estimates, inverse operators, differentiation, singular integrals and positivity inequalities. |
| [Fock](WeakCoupling/Fock) and [Energy](WeakCoupling/Energy) | Sector decompositions, operator-valued kernels, annihilation fields, cores and energy-space maps. |
| [Interaction](WeakCoupling/Interaction) and [Hamiltonian](WeakCoupling/Hamiltonian) | Coupling-dependent form estimates and their identification with the library's Hamiltonian; compressed sector operators. |
| [Symmetry](WeakCoupling/Symmetry) | Reflection and conjugation identities for the objects entering the proof. |
| [GroundState](WeakCoupling/GroundState) and [Feshbach](WeakCoupling/Feshbach) | Vacuum Schur function, eigenvector construction and one-phonon reduction. |
| [Resolvent](WeakCoupling/Resolvent) and [SelfEnergy](WeakCoupling/SelfEnergy) | Auxiliary inverses, parameter regularity and self-energy estimates. |
| [Cutoff](WeakCoupling/Cutoff) and [PullThrough](WeakCoupling/PullThrough) | Cutoff operator domains, convergence and pull-through identities. |
| [Kernel](WeakCoupling/Kernel) | Integral representation, derivatives and cancellation estimates. |
| [GroundSource](WeakCoupling/GroundSource) | Ground-state source equations and the infrared saturation identity. |
| [WeightedEquation](WeakCoupling/WeightedEquation) and [Threshold](WeakCoupling/Threshold) | Weighted solutions, momentum comparison and threshold positivity. |
| [SmallCoupling](WeakCoupling/SmallCoupling) and [Spectrum](WeakCoupling/Spectrum) | A common positive coupling cutoff and the final spectral argument. |

</details>

### Connection to the Hamiltonian

The main theorem refers directly to the library's signed fiber Hamiltonian.
The paper's quantitative estimates are connected to that operator through the
following proved identities:

1. [`Energy.embedding_eq`](WeakCoupling/Energy/Embedding.lean) identifies the
   energy-space embedding with the library's embedding into Fock space.
2. [`Fock.scalar_field`](WeakCoupling/Fock/Kernel/Scalar.lean) identifies the
   scalar specialization of the operator-valued field with the ordinary Fock
   field, including its domain.
3. [`Interaction.cutoffForm_eq`](WeakCoupling/Interaction/Identification.lean)
   identifies the cutoff forms. Uniqueness of their limit gives
   `Interaction.form_eq`.
4. [`Hamiltonian.form_associatedOperator`](WeakCoupling/Hamiltonian/Basic.lean)
   identifies the associated operator using the representation theorem.

The construction of the underlying Hamiltonians is described in
[PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).
The included source snapshot is recorded in
[`verification/library.json`](verification/library.json). Its files remain
independent of subsequent changes to the upstream repository.

## Build and verification

Install [elan](https://github.com/leanprover/elan), then run the following commands
from this repository's directory. The Lean version is pinned in
[`lean-toolchain`](lean-toolchain), and dependency revisions are pinned in
[`lake-manifest.json`](lake-manifest.json).

```bash
lake exe cache get
lake build
```

For a clean build of every source module, an explicit check of the main theorem,
and an exhaustive axiom audit, run:

```bash
python3 scripts/verify.py --clean
```

The audit permits only `propext`, `Classical.choice` and `Quot.sound`. It includes
private and generated declarations, and builds every local module even if it
is not imported by the main theorem. The verification also checks the frozen
library and records hashes of the source and build configuration. To check that
a successful local verification record still describes the current files, run:

```bash
python3 scripts/verify.py --check-report
```

[GitHub Actions](.github/workflows/verify.yml) runs the same verification on pushes
and pull requests, and saves the build log and verification record as artifacts.

## License

[Apache 2.0](LICENSE).
