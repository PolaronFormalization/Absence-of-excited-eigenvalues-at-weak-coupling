module

public import WeakCoupling.Resolvent.Regularity.RelativeJets
public import WeakCoupling.Interaction.Limit

/-!
# Derivatives of the interaction factors

Differentiated inverse weights are transported to a fixed fiber energy space. Pairing them with the singular interaction gives bounded forms and their Riesz operators, with uniform norm estimates.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Regularity

def originalWeightJet (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (he : e ≤ 0) : Hamiltonian.HighSectorSpace n →L[ℂ] EnergySpace (-p0) :=
  (Resolvent.Auxiliary.toEnergy n e p0 he).comp (Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p0 p he)

theorem originalWeightJet_physical (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (u : Hamiltonian.HighSectorSpace n) :
    Energy.embedding (-p0) (originalWeightJet is n e p0 p he.2 u) =
      (Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he.2 u : Fock.Space) := by
  change Energy.embedding (-p0) (Resolvent.Auxiliary.toEnergy n e p0 he.2
    (Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p0 p he.2 u)) = _
  rw [Resolvent.Auxiliary.toEnergy_physical n e p0 hn he]
  have h := congrArg (fun A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => (A u : Fock.Space))
    (Resolvent.Weights.auxiliaryFixedEnergyWeightJet_physical is n e p0 p he.2)
  exact h

theorem originalWeightJet_change (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (u : Hamiltonian.HighSectorSpace n) :
    originalWeightJet is n e p0 p he.2 u =
      Energy.coordinateChange (-p0) (-p)
        (Resolvent.Auxiliary.energyLift n e p he.2 (relativeWeightJet is n e p he.2 u)) := by
  apply Energy.embedding_injective (-p0)
  rw [originalWeightJet_physical is n e p0 p hn he,
    Energy.coordinateChange_intertwines,Resolvent.Auxiliary.energyLift_physical n e p hn he]
  have h := congrArg (fun A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => (A u : Fock.Space))
    (relativeWeightJet_factor is n e p he.2)
  exact h.symm

def interactionJetPair (g : ℝ) (is js : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (relativeWeightJet is n e p he).adjoint.comp
    ((Resolvent.Auxiliary.interactionOperator g n e p he).comp (relativeWeightJet js n e p he))

theorem interactionJetPair_spec (g : ℝ) (is js : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (w u : Hamiltonian.HighSectorSpace n) :
    Interaction.form g (-p0) (originalWeightJet is n e p0 p he.2 w)
      (originalWeightJet js n e p0 p he.2 u) =
        ⟪w,interactionJetPair g is js n e p he.2 u⟫_ℂ := by
  rw [originalWeightJet_change is n e p0 p hn he,
    originalWeightJet_change js n e p0 p hn he,Interaction.form_change]
  simp only [interactionJetPair,ContinuousLinearMap.comp_apply,
    (relativeWeightJet is n e p he.2).adjoint_inner_right]
  exact Analysis.Forms.formRepresentative_spec (Resolvent.Auxiliary.interactionForm g n e p he.2) _ _

theorem interactionJetPair_norm_le (g : ℝ) (is js : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) (hg : |g| ≤ 1) :
    ‖interactionJetPair g is js n e p he‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length * Analysis.WeightCalculus.scalarDerivativeCoefficientBound js.length *
        Resolvent.Auxiliary.resolventConstant * |g| := by
  let A := relativeWeightJet is n e p he
  let B := relativeWeightJet js n e p he
  let T := Resolvent.Auxiliary.interactionOperator g n e p he
  have hA : ‖A.adjoint‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length :=
    (ContinuousLinearMap.adjoint.norm_map A).trans_le (relativeWeightJet_norm_le is n e p he)
  have hB : ‖B‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound js.length := relativeWeightJet_norm_le js n e p he
  have hT : ‖T‖ ≤ Resolvent.Auxiliary.resolventConstant*|g| := Resolvent.Auxiliary.interactionOperator_norm_le g n e p he hg
  have hc : 0 ≤ Resolvent.Auxiliary.resolventConstant*|g| := mul_nonneg Resolvent.Auxiliary.resolventConstant_pos.le (abs_nonneg g)
  have hTB := mul_le_mul hT hB B.opNorm_nonneg hc
  have hprod := mul_le_mul hA hTB (mul_nonneg T.opNorm_nonneg B.opNorm_nonneg)
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)
  change ‖A.adjoint.comp (T.comp B)‖ ≤ _
  calc
    _ ≤ ‖A.adjoint‖*‖T.comp B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A.adjoint‖*(‖T‖*‖B‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) A.adjoint.opNorm_nonneg
    _ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length *
        ((Resolvent.Auxiliary.resolventConstant*|g|)*Analysis.WeightCalculus.scalarDerivativeCoefficientBound js.length) := hprod
    _ = _ := by ring

end WeakCoupling.Resolvent.Regularity
