module

public import WeakCoupling.Resolvent.Weights.AuxiliarySymbolDerivatives
public import WeakCoupling.Resolvent.Weights.MultiplierCoordinates

/-!
# Physical inverse-weight derivatives

The measurable derivative symbols define bounded multipliers on the high-particle Fock sector. Their almost-everywhere actions and uniform norms are recorded.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Weights

def boundedHighFockAction (n : ℕ) (a : ∀ m, Fock.Configuration m → ℝ)
    (ha : ∀ m, Measurable (a m)) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ m K, |a m K| ≤ C)
    (hp : ∀ m (tau : Equiv.Perm (Fin m)) K, a m (fun i => K (tau i)) = a m K) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n := by
  let L := (Fock.Core.boundedMultiplier a ha C hC hb hp).comp (Hamiltonian.HighSectorSpace n).subtypeL
  apply L.codRestrict (Hamiltonian.HighSectorSpace n)
  intro f
  apply (Hamiltonian.highSector_mem_iff n _).mpr
  change Fock.highSectorProjection n (Fock.Core.boundedMultiplier a ha C hC hb hp (f : Fock.Space)) =
    Fock.Core.boundedMultiplier a ha C hC hb hp (f : Fock.Space)
  apply lp.ext
  funext m
  rw [Fock.highSectorProjection_apply]
  by_cases hnm : n ≤ m
  · rw [ite_eq_left hnm]
  · rw [ite_eq_right hnm]
    have hf := congrArg (fun u : Fock.Space => u m) ((Hamiltonian.highSector_mem_iff n f).mp f.property)
    have hf0 : (f : Fock.Space) m = 0 := by
      simpa only [Fock.highSectorProjection_apply,ite_eq_right hnm] using hf.symm
    change (0 : Fock.Sector m) = Fock.Core.boundedSectorMultiplier a ha C hb hp m ((f : Fock.Space) m)
    rw [hf0,map_zero]

theorem boundedHighFockAction_ae (n : ℕ) (a : ∀ m, Fock.Configuration m → ℝ)
    (ha : ∀ m, Measurable (a m)) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ m K, |a m K| ≤ C)
    (hp : ∀ m (tau : Equiv.Perm (Fin m)) K, a m (fun i => K (tau i)) = a m K)
    (f : Hamiltonian.HighSectorSpace n) (m : ℕ) :
    (fun K => (a m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((boundedHighFockAction n a ha C hC hb hp f : Fock.Space) m) :=
  Fock.Core.boundedMultiplier_ae a ha C hC hb hp (f : Fock.Space) m

def auxiliaryPhysicalWeightJet (is : List (Fin 3)) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  match is with
  | [] => Resolvent.Auxiliary.physicalFreeInverse n e p he
  | i::is => boundedHighFockAction n (auxiliaryInverseWeightJet (i::is) n e p)
      (fun m => auxiliaryInverseWeightJet_measurable (i::is) n m e p)
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (i::is).length)
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (i::is).length)
      (fun m K => auxiliaryInverseWeightJet_bound (i::is) n m e p he K)
      (fun m tau K => auxiliaryInverseWeightJet_permutation (i::is) n m e p tau K)

theorem auxiliaryPhysicalWeightJet_nil (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    auxiliaryPhysicalWeightJet [] n e p he = Resolvent.Auxiliary.physicalFreeInverse n e p he := rfl

theorem auxiliaryPhysicalWeightJet_ae (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) (f : Hamiltonian.HighSectorSpace n) :
    (fun K => (auxiliaryInverseWeightJet is n e p m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((auxiliaryPhysicalWeightJet is n e p he f : Fock.Space) m) := by
  cases is with
  | nil => exact auxiliaryPhysicalFreeInverse_jet_ae n m e p he f
  | cons i is => exact boundedHighFockAction_ae n _ _ _ _ _ _ f m

theorem auxiliaryPhysicalWeightJet_norm_le (is : List (Fin 3)) (n : ℕ)
    (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    ‖auxiliaryPhysicalWeightJet is n e p he‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length := by
  apply operator_norm_le_of_ae_multiplier_coordinates
    (Hamiltonian.HighSectorSpace n).subtypeₗᵢ (Hamiltonian.HighSectorSpace n).subtypeₗᵢ
    (auxiliaryPhysicalWeightJet is n e p he)
    (fun m K => (auxiliaryInverseWeightJet is n e p m K : ℂ))
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length) (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)
  · intro m K
    simpa only [Complex.norm_real,Real.norm_eq_abs] using auxiliaryInverseWeightJet_bound is n m e p he K
  · intro f m
    exact auxiliaryPhysicalWeightJet_ae is n m e p he f

def auxiliaryPhysicalWeightJetChart (n : ℕ) (e : ℝ) (he : e ≤ 0)
    (is : List (Fin 3)) (p : Fin 3 → ℝ) : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  auxiliaryPhysicalWeightJet is n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he

theorem auxiliaryPhysicalWeightJetChart_ae (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (he : e ≤ 0) (p : Fin 3 → ℝ) (f : Hamiltonian.HighSectorSpace n) :
    (fun K => (auxiliaryInverseWeightJetChart is n e p m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((auxiliaryPhysicalWeightJetChart n e he is p f : Fock.Space) m) :=
  auxiliaryPhysicalWeightJet_ae is n m e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he f

end WeakCoupling.Resolvent.Weights
