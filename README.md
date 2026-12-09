# Absence of excited states for the Fröhlich polaron

A Lean 4 / Mathlib formalization of the absence of excited bound states at weak
coupling, for the Fröhlich fiber Hamiltonians with total momentum
$\lVert P\rVert\leq 1/4$. The mathematical arguments are based on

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
\sigma(H_g(P))\cap(-\infty,E_g(0)+1)=\{E_g(P)\}.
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

## The main theorem in Lean

The main result is formalized in
[`WeakCoupling.absence`](WeakCoupling/Main.lean):

```lean
open Froehlich.Signed.Fiber

theorem absence :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g : ℝ) (P : _root_.Fock.Momentum),
      |g| < g₀ → ‖P‖ ≤ 1 / 4 →
        ((hamiltonian g P).realSpectrum ∩
          Set.Iio ((hamiltonian g 0).groundEnergy + 1) =
          {(hamiltonian g P).groundEnergy}) ∧
        (hamiltonian g P).HasEigenvalue (hamiltonian g P).groundEnergy
```

To facilitate mathematical inspection of this statement, we briefly
explain the definitions entering it. The quantifiers specify a single
positive coupling cutoff `g₀`, independent of `g` and `P`. The two
hypotheses are `|g| < g₀` and `‖P‖ ≤ 1 / 4`. The notation `Set.Iio a`
denotes the open interval $(-\infty,a)$, and the braces denote a
singleton. The two conclusions are joined by `∧`.

### Hamiltonian

The declaration `hamiltonian` refers to
[`Froehlich.Signed.Fiber.hamiltonian`](Froehlich/Coupling/Fiber.lean):

```lean
def hamiltonian (g : ℝ) (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  (form g P).associatedOperator
```

Here [`Fock.Momentum`](MathPhys/QFT/Fock/Configuration.lean) is the
three-dimensional Euclidean space and
[`Fock.Space`](MathPhys/QFT/Fock/Basic.lean) is the bosonic Fock space.

The Hamiltonian is the self-adjoint operator associated with the
quadratic form of

$$
H_g(P)=(P-P_f)^2+N+\phi(v_g),
\qquad v_g(k)=\frac{g}{|k|}.
$$

The construction of the Hamiltonian and its fundamental properties
are described in
[PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary),
whose source files are included in this repository.

### Spectrum

The spectral notions are defined in the general analysis library.
In [`Spectral/Basic.lean`](MathPhys/Analysis/Spectral/Basic.lean),
the complex resolvent set and the spectrum are defined by

```lean
def complexResolventSet (A : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ R : H →L[ℂ] H, A.IsResolvent z R}

def complexSpectrum (A : H →ₗ.[ℂ] H) : Set ℂ :=
  A.complexResolventSetᶜ
```

The predicate [`IsResolvent`](MathPhys/Analysis/Operators/Resolvent.lean)
states that $R$ is the bounded, everywhere-defined inverse of $A-zI$.

The real spectrum is obtained by restricting the spectral parameter
to the real axis:

```lean
def realResolventSet (A : H →ₗ.[ℂ] H) : Set ℝ :=
  Complex.ofReal ⁻¹' A.complexResolventSet

def realSpectrum (A : H →ₗ.[ℂ] H) : Set ℝ :=
  A.realResolventSetᶜ
```

Since the Hamiltonian is
[self-adjoint](Froehlich/Coupling/Fiber.lean),
its entire spectrum is real, as established by
[`complexSpectrum_eq_image`](MathPhys/Analysis/Spectral/SelfAdjoint.lean).

### Ground-state energy and eigenvalues

The ground-state energy is defined in
[`Spectral/GroundEnergy.lean`](MathPhys/Analysis/Spectral/GroundEnergy.lean)
as the infimum of the real spectrum:

```lean
def groundEnergy (A : H →ₗ.[ℂ] H) : ℝ :=
  sInf A.realSpectrum
```

For the Hamiltonians in the theorem, the spectrum is bounded below
([lower bound](Froehlich/Coupling/Fiber.lean)) and nonempty
([ground-state construction](WeakCoupling/GroundState/Construction.lean)).
Thus `sInf` represents the finite spectral infimum $E_g(P)$.

The existence of an eigenvalue is defined in
[`Spectral/Eigenvalues.lean`](MathPhys/Analysis/Spectral/Eigenvalues.lean):

```lean
def HasEigenvalue (A : H →ₗ.[ℂ] H) (E : ℝ) : Prop :=
  ∃ u : A.domain, (u : H) ≠ 0 ∧ A u = (E : ℂ) • (u : H)
```

In particular, the eigenvector is required to be nonzero and to
belong to the operator domain, rather than merely the form domain.
Together, these definitions specify the operator and all spectral
notions in the theorem. The remaining notation is standard Lean and
Mathlib notation for quantifiers, inequalities and sets.

## Source structure

The source files are organized into three main directories:

| Directory | Mathematical content |
| --- | --- |
| [`MathPhys/`](MathPhys) | General analysis and mathematical quantum field theory. |
| [`Froehlich/`](Froehlich) | Fröhlich Hamiltonians, domains, transformations and coupling conventions. |
| [`WeakCoupling/`](WeakCoupling) | Additional mathematical results and the proof of the absence theorem. |

The first two directories contain a fixed copy of the corresponding
sources from [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).

<details>
<summary><strong>Mathematical contents of WeakCoupling/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Analysis](WeakCoupling/Analysis) | Additional general mathematical results. |
| [Fock](WeakCoupling/Fock), [Energy](WeakCoupling/Energy), [Interaction](WeakCoupling/Interaction), [Hamiltonian](WeakCoupling/Hamiltonian), [Cutoff](WeakCoupling/Cutoff), [Symmetry](WeakCoupling/Symmetry) | Additional operator and form estimates for the model. |
| [GroundState](WeakCoupling/GroundState), [Feshbach](WeakCoupling/Feshbach), [Resolvent](WeakCoupling/Resolvent), [SelfEnergy](WeakCoupling/SelfEnergy) | Ground-state construction and spectral reductions. |
| [PullThrough](WeakCoupling/PullThrough), [Kernel](WeakCoupling/Kernel), [GroundSource](WeakCoupling/GroundSource), [WeightedEquation](WeakCoupling/WeightedEquation), [Threshold](WeakCoupling/Threshold) | Pull-through identities, kernel estimates and threshold positivity. |
| [SmallCoupling](WeakCoupling/SmallCoupling), [Spectrum](WeakCoupling/Spectrum) | Weak-coupling estimates and spectral exclusion. |

</details>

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
