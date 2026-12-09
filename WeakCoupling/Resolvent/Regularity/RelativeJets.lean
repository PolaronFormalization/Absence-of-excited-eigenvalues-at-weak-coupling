module

public import WeakCoupling.Resolvent.Weights.FixedEnergyPhysical
public import WeakCoupling.Resolvent.Auxiliary.EnergyEquivalence

/-!
# Relative derivatives of inverse weights

Each differentiated inverse-weight multiplier factors through the undifferentiated free inverse with a uniformly bounded relative multiplier. The zeroth relative derivative is the identity.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

theorem energyEmbedding_injective (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Function.Injective (Resolvent.Auxiliary.energyEmbedding n e p he) := by
  intro u v h
  apply Subtype.ext
  apply Resolvent.Auxiliary.fullEmbedding_injective n e p he
  exact congrArg (fun z : Hamiltonian.HighSectorSpace n => (z : Fock.Space)) h

theorem physicalFreeInverse_injective (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Function.Injective (Resolvent.Auxiliary.physicalFreeInverse n e p he) := by
  intro u v h
  apply (Resolvent.Auxiliary.freeInverseEnergy n e p he).injective
  apply energyEmbedding_injective n e p he
  exact h

def relativeWeightJet (is : List (Fin 3)) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (Resolvent.Auxiliary.energyCoordinates n e p he).toLinearIsometry.toContinuousLinearMap.comp
    (Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p p he)

theorem relativeWeightJet_norm_le (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) :
    ‖relativeWeightJet is n e p he‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length := by
  have hb := Resolvent.Weights.auxiliaryFixedEnergyWeightJet_norm_le is n e p p he
  simp only [sub_self,norm_zero,add_zero,mul_one] at hb
  apply ContinuousLinearMap.opNorm_le_bound _ (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)
  intro u
  change ‖Resolvent.Auxiliary.energyCoordinates n e p he (Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p p he u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p p he).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg u))

theorem relativeWeightJet_factor (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) :
    (Resolvent.Auxiliary.physicalFreeInverse n e p he).comp (relativeWeightJet is n e p he) =
      Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he := by
  rw [← Resolvent.Weights.auxiliaryFixedEnergyWeightJet_physical is n e p p he]
  apply ContinuousLinearMap.ext
  intro u
  change Resolvent.Auxiliary.energyEmbedding n e p he
    (Resolvent.Auxiliary.freeInverseEnergy n e p he
      (Resolvent.Auxiliary.energyCoordinates n e p he (Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p p he u))) = _
  rw [Resolvent.Auxiliary.freeInverseEnergy,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem relativeWeightJet_nil (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    relativeWeightJet [] n e p he = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply physicalFreeInverse_injective n e p he
  have h := congrArg (fun A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => A u)
    (relativeWeightJet_factor [] n e p he)
  simpa only [ContinuousLinearMap.comp_apply,Resolvent.Weights.auxiliaryPhysicalWeightJet_nil,
    one_apply_eq_self] using h

end WeakCoupling.Resolvent.Regularity
