module

public import WeakCoupling.Resolvent.Weights.FixedEnergyJets

/-!
# Coordinates in a fixed energy space

In the isometric coordinates of a fixed energy space, the differentiated inverse weights are ordinary multiplication operators with normalized symbols.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Weights

def auxiliaryFixedEnergyJetCoordinates (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (Resolvent.Auxiliary.energyCoordinates n e p0 he).toLinearIsometry.toContinuousLinearMap.comp
    (auxiliaryFixedEnergyWeightJet is n e p0 p he)

theorem auxiliaryFixedEnergyJetCoordinates_ae (is : List (Fin 3)) (n m : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) (f : Hamiltonian.HighSectorSpace n) :
    (fun K => ((Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K : ℝ) : ℂ) •
      Energy.physicalSector m ((f : Fock.Space) m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((auxiliaryFixedEnergyJetCoordinates is n e p0 p he f : Fock.Space) m) := by
  let a : ∀ m, Fock.Configuration m → ℝ :=
    fun m K => Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K
  let C := Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(1+‖p0-p‖)
  have hC : 0 ≤ C := mul_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length) (by positivity)
  have ha : ∀ m, Measurable (a m) := fun m =>
    (Resolvent.Auxiliary.weight_measurable n e p0 m).mul (auxiliaryInverseWeightJet_measurable is n m e p)
  have hb : ∀ m K, |a m K| ≤ C := fun m K =>
    auxiliaryInverseWeightJet_fixed_weight_bound is n m e he p0 p K
  have hp : ∀ m (tau : Equiv.Perm (Fin m)) K, a m (fun j => K (tau j)) = a m K := by
    intro m tau K
    dsimp only [a]
    rw [Resolvent.Auxiliary.weight_permutation n m e p0 tau K,
      auxiliaryInverseWeightJet_permutation is n m e p tau K]
  have hcoord : auxiliaryFixedEnergyJetCoordinates is n e p0 p he f =
      boundedHighFockAction n a ha C hC hb hp f := by
    change (Resolvent.Auxiliary.energyCoordinates n e p0 he)
      ((Resolvent.Auxiliary.energyCoordinates n e p0 he).symm (boundedHighFockAction n a ha C hC hb hp f)) = _
    exact (Resolvent.Auxiliary.energyCoordinates n e p0 he).apply_symm_apply _
  rw [hcoord]
  exact boundedHighFockAction_ae n a ha C hC hb hp f m

end WeakCoupling.Resolvent.Weights
