module

public import WeakCoupling.Resolvent.Weights.PhysicalJets
public import WeakCoupling.Resolvent.Weights.WeightComparison

/-!
# Inverse-weight derivatives with a fixed target

Normalizing by a fixed reference weight defines bounded derivative operators into one fixed energy space. Global and local weight comparisons give their norm estimates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Weights

def auxiliaryFixedEnergyWeightJet (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he :=
  (Resolvent.Auxiliary.freeInverseEnergy n e p0 he).toLinearIsometry.toContinuousLinearMap.comp
    (boundedHighFockAction n
      (fun m K => Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K)
      (fun m => (Resolvent.Auxiliary.weight_measurable n e p0 m).mul
        (auxiliaryInverseWeightJet_measurable is n m e p))
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(1+‖p0-p‖))
      (mul_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)
        (by positivity))
      (fun m K => auxiliaryInverseWeightJet_fixed_weight_bound is n m e he p0 p K)
      (by
        intro m tau K
        rw [Resolvent.Auxiliary.weight_permutation n m e p0 tau K,
          auxiliaryInverseWeightJet_permutation is n m e p tau K]))

theorem auxiliaryFixedEnergyWeightJet_norm_le (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) :
    ‖auxiliaryFixedEnergyWeightJet is n e p0 p he‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(1+‖p0-p‖) := by
  let C := Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(1+‖p0-p‖)
  have hC : 0 ≤ C := mul_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)
    (by positivity)
  let a : ∀ m, Fock.Configuration m → ℝ :=
    fun m K => Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K
  have ha : ∀ m, Measurable (a m) := fun m =>
    (Resolvent.Auxiliary.weight_measurable n e p0 m).mul
      (auxiliaryInverseWeightJet_measurable is n m e p)
  have hb : ∀ m K, |a m K| ≤ C := fun m K =>
    auxiliaryInverseWeightJet_fixed_weight_bound is n m e he p0 p K
  have hp : ∀ m (tau : Equiv.Perm (Fin m)) K,
      a m (fun i => K (tau i)) = a m K := by
    intro m tau K
    dsimp only [a]
    rw [Resolvent.Auxiliary.weight_permutation n m e p0 tau K,
      auxiliaryInverseWeightJet_permutation is n m e p tau K]
  let L : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
    boundedHighFockAction n a ha C hC hb hp
  have hL : ‖L‖ ≤ C := by
    apply operator_norm_le_of_ae_multiplier_coordinates
      (Hamiltonian.HighSectorSpace n).subtypeₗᵢ (Hamiltonian.HighSectorSpace n).subtypeₗᵢ L
      (fun m K => (a m K : ℂ)) C hC
    · intro m K
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hb m K
    · intro f m
      exact boundedHighFockAction_ae n a ha C hC hb hp f m
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  change ‖(Resolvent.Auxiliary.freeInverseEnergy n e p0 he) (L f)‖ ≤ C*‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm L f).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg f))

theorem auxiliaryFixedEnergyWeightJet_local_norm_le (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) (hp : ‖p0-p‖ ≤ 1) :
    ‖auxiliaryFixedEnergyWeightJet is n e p0 p he‖ ≤
      2*Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length := by
  have h := auxiliaryFixedEnergyWeightJet_norm_le is n e p0 p he
  have hc := Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length
  nlinarith

end WeakCoupling.Resolvent.Weights
