module

public import WeakCoupling.Analysis.Spectral.Intervals
public import MathPhys.Analysis.Spectral.SelfAdjoint

/-!
# Resolvent

Bounded two-sided inverse characterizations of the spectrum of the fiber Hamiltonian.
-/

@[expose] public section

namespace WeakCoupling.Analysis.Spectral

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem associated_realSpectrum_preimage (d : MathPhys.CoerciveForm V H) :
    LinearPMap.realSpectrum (MathPhys.CoerciveForm.associatedOperator d) =
      Complex.ofReal ⁻¹' LinearPMap.complexSpectrum (MathPhys.CoerciveForm.associatedOperator d) := rfl

theorem associated_realResolvent_preimage (d : MathPhys.CoerciveForm V H) :
    LinearPMap.realResolventSet (MathPhys.CoerciveForm.associatedOperator d) =
      Complex.ofReal ⁻¹' LinearPMap.complexResolventSet (MathPhys.CoerciveForm.associatedOperator d) := rfl

theorem associated_nonreal_resolvent (d : MathPhys.CoerciveForm V H)
    (z : ℂ) (hz : z.im ≠ 0) : z ∈ LinearPMap.complexResolventSet (MathPhys.CoerciveForm.associatedOperator d) := by
  exact d.associatedOperator.nonreal_mem_resolventSet d.associatedOperator_isSelfAdjoint z hz
end WeakCoupling.Analysis.Spectral
