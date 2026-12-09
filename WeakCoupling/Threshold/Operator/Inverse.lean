module

public import WeakCoupling.Threshold.Operator.GroundSmallness
public import WeakCoupling.Analysis.Operators.NearIdentity

/-!
# Inverse

The near-identity estimate gives a two-sided bounded inverse of the threshold operator.
The inverse preserves self-adjointness and conjugation symmetry.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

def hilbertInverse : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
  Analysis.Operators.nearIdentityInverse (hilbertOperator e he g hg hs C hC hquad P hP)

variable (hN : ‖hilbertOperator e he g hg hs C hC hquad P hP-1‖ ≤ 1/2)

include hN in
theorem hilbertInverse_spec :
    hilbertInverse e he g hg hs C hC hquad P hP * hilbertOperator e he g hg hs C hC hquad P hP = 1 ∧
    hilbertOperator e he g hg hs C hC hquad P hP * hilbertInverse e he g hg hs C hC hquad P hP = 1 ∧
    ‖hilbertInverse e he g hg hs C hC hquad P hP‖ ≤ 2 :=
  Analysis.Operators.nearIdentityInverse_spec (hilbertOperator e he g hg hs C hC hquad P hP) hN

include hN in
theorem hilbertOperator_quadratic_lower (f : Fock.OneParticleSpace) :
    ‖f‖^2/2 ≤ (⟪f,hilbertOperator e he g hg hs C hC hquad P hP f⟫_ℂ).re :=
  Analysis.Operators.nearIdentity_quadratic_lower (hilbertOperator e he g hg hs C hC hquad P hP) hN f

include hN in
theorem hilbertInverse_isSelfAdjoint :
    (hilbertInverse e he g hg hs C hC hquad P hP).adjoint =
      hilbertInverse e he g hg hs C hC hquad P hP := by
  have hI := hilbertInverse_spec e he g hg hs C hC hquad P hP hN
  exact Analysis.Operators.inverse_isSelfAdjoint _ _ (hilbertOperator_isSelfAdjoint e he g hg hs C hC hquad P hP)
    hI.1 hI.2.1

include hN in
theorem hilbertInverse_conjugation (f : Fock.OneParticleSpace) :
    hilbertInverse e he g hg hs C hC hquad P hP (_root_.Fock.oneParticleConjugation f) =
      _root_.Fock.oneParticleConjugation (hilbertInverse e he g hg hs C hC hquad P hP f) := by
  let B := hilbertOperator e he g hg hs C hC hquad P hP
  let I := hilbertInverse e he g hg hs C hC hquad P hP
  have hI := hilbertInverse_spec e he g hg hs C hC hquad P hP hN
  have hl : Function.LeftInverse I B := by
    intro u
    have h := congrArg (fun T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace => T u) hI.1
    change I (B u) = u at h
    exact h
  have hr (u : Fock.OneParticleSpace) : B (I u) = u := by
    have h := congrArg (fun T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace => T u) hI.2.1
    exact h
  have hconj (u : Fock.OneParticleSpace) : B (_root_.Fock.oneParticleConjugation u) = _root_.Fock.oneParticleConjugation (B u) :=
    hilbertOperator_conjugation e he g hg hs C hC hquad P hP u
  apply hl.injective
  change B (I (_root_.Fock.oneParticleConjugation f)) = B (_root_.Fock.oneParticleConjugation (I f))
  rw [hr,hconj,hr]

end WeakCoupling.Threshold.Operator
