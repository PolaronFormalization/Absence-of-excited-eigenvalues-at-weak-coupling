module

public import MathPhys.Analysis.Spectral.Basic
public import MathPhys.Analysis.Spectral.Eigenvalues
public import MathPhys.Analysis.Spectral.GroundEnergy

/-!
# Real resolvent parameters

The real resolvent set is the restriction of the complex resolvent set to
real spectral parameters. Spectrum, ground energy, and operator-domain
eigenvectors are those of the underlying analysis library.
-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp] theorem realResolventSet_eq_preimage (A : H →ₗ.[ℂ] H) :
    A.realResolventSet = Complex.ofReal ⁻¹' A.complexResolventSet := rfl

end LinearPMap
