module

public import WeakCoupling.Resolvent.Weights.FixedEnergyCoordinates

/-!
# Physical action of fixed-target derivatives

Embedding each fixed-target weight derivative into Fock space gives the corresponding physical multiplication operator. At order zero this is the physical free inverse.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Weights

theorem auxiliaryFixedEnergyWeightJet_physical (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) :
    (Resolvent.Auxiliary.energyEmbedding n e p0 he).comp (auxiliaryFixedEnergyWeightJet is n e p0 p he) =
      auxiliaryPhysicalWeightJet is n e p he := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply lp.ext
  funext m
  apply (Energy.physicalSector m).injective
  apply Lp.ext
  let u := auxiliaryFixedEnergyWeightJet is n e p0 p he f
  have hw := Resolvent.Auxiliary.weightedCoordinates_physical n m e p0 he u
  have hc := auxiliaryFixedEnergyJetCoordinates_ae is n m e p0 p he f
  have hg := auxiliaryPhysicalWeightJet_ae is n m e p he f
  change (fun K => ((Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K : ℝ) : ℂ) •
      Energy.physicalSector m ((f : Fock.Space) m) K) =ᵐ[Fock.sectorMeasure m]
    Energy.physicalSector m (Resolvent.Auxiliary.weightedCoordinates n e p0 he (u : Resolvent.Auxiliary.AuxiliaryFullEnergy n e p0 he) m) at hc
  filter_upwards [hw,hc,hg] with K hwK hcK hgK
  have hW : (Resolvent.Auxiliary.weight n e p0 m K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Resolvent.Auxiliary.weight_ge_one n m e p0 he K)))
  apply mul_left_cancel₀ hW
  change (Resolvent.Auxiliary.weight n e p0 m K : ℂ)*
      Energy.physicalSector m (Resolvent.Auxiliary.fullEmbedding n e p0 he (u : Resolvent.Auxiliary.AuxiliaryFullEnergy n e p0 he) m) K = _
  rw [hwK,← hcK,← hgK]
  simp only [Complex.ofReal_mul,smul_eq_mul]
  ring

theorem auxiliaryFixedEnergyWeightJet_zero_physical (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) :
    (Resolvent.Auxiliary.energyEmbedding n e p0 he).comp (auxiliaryFixedEnergyWeightJet [] n e p0 p he) =
      Resolvent.Auxiliary.physicalFreeInverse n e p he :=
  auxiliaryFixedEnergyWeightJet_physical [] n e p0 p he

end WeakCoupling.Resolvent.Weights
