module

public import WeakCoupling.Cutoff.Inverse.UniformInverse
public import WeakCoupling.Cutoff.Inverse.Annihilation
public import WeakCoupling.Cutoff.Inverse.Fields
public import WeakCoupling.Cutoff.Inverse.CorrectionError
public import WeakCoupling.Resolvent.Auxiliary.Construction

/-!
# The cutoff inverse convergence theorem

The inverse, source, annihilation-field, and Schur-correction conclusions are assembled
in one convergence statement. The fixed-energy statement specializes to the zero-
momentum ground energy for sufficiently small signed coupling.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse
 def Convergence (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  (∀ (n : ℕ) (_hn : n ≤ 2) (p : Fock.Momentum) (Λ : Analysis.PositiveCutoff),
    ‖resolvent n e p he Λ g hg hsmall‖ ≤ 2 ∧
    ‖extendedResolvent n e p he Λ g hg hsmall‖ ≤ 2 ∧
    LinearPMap.IsResolvent (Hamiltonian.compressed g (-p) n (some Λ)) ((e-1+(n : ℝ) : ℝ) : ℂ)
      (resolvent n e p he Λ g hg hsmall)) ∧
  (∀ (n : ℕ) (hn : n ≤ 2) (p0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => referenceInverse n e p0 p hn he g hg hsmall Λ)
      (fun p : Fock.Momentum => singularReferenceInverse n e p0 p hn he g hg hsmall) atTop K) ∧
  (∀ (p0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum =>
        highEnergyCoordinateChange (-p0) (-p) 1 (groundSourceSolution e p he g hg hsmall Λ))
      (fun p : Fock.Momentum => highEnergyCoordinateChange (-p0) (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall)) atTop K) ∧
  (∀ (p0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => energyAnnihilation p0 1
        (highEnergyCoordinateChange (-p0) (-p) 1 (groundSourceSolution e p he g hg hsmall Λ)))
      (fun p : Fock.Momentum => energyAnnihilation p0 1
        (highEnergyCoordinateChange (-p0) (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall))) atTop K) ∧
  (∀ (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff), 1 ≤ Λ.val →
    ‖coupling g P Λ-Feshbach.coupling g P‖ ≤ Real.sqrt 2*Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val) ∧
  (∀ (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff), 1 ≤ Λ.val →
    ‖schurCorrection e P he g hg hsmall Λ-singularSchurCorrection e P he g hg hsmall‖ ≤
      (12*(Real.sqrt 2*Interaction.mixedConstant*|g|)*(Real.sqrt 2*Interaction.LiebYamazaki.tailConstant*|g|) +
        36*(Real.sqrt 2*Interaction.mixedConstant*|g|)^2*Interaction.LiebYamazaki.tailConstant*|g|)/Real.sqrt Λ.val)

theorem convergence_at_energy (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    Convergence e he g hg hsmall := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n hn p Λ
    exact ⟨resolvent_norm_le n e p he Λ g hg hsmall,
      extendedResolvent_norm_le n e p he Λ g hg hsmall,
      resolvent_isResolvent n e p hn he Λ g hg hsmall⟩
  · intro n hn p0 K hK
    exact referenceInverse_uniform_on_bounded n e p0 hn he g hg hsmall K hK
  · intro p0 K hK
    simpa only [←referenceGroundSource_eq,←singularReferenceGroundSource_eq] using
      referenceSourceSolution_uniform_on_bounded 1 e p0 (by norm_num) he g hg hsmall K hK
  · intro p0 K hK
    simpa only [←referenceGroundSource_eq,←singularReferenceGroundSource_eq] using
      referenceAnnihilation_uniform_on_bounded 1 e p0 (by norm_num) he g hg hsmall K hK
  · intro P Λ hΛ
    exact coupling_error g P Λ hΛ
  · intro P Λ hΛ
    exact schurCorrection_error e P he g hg hsmall Λ hΛ

theorem convergence : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      Convergence (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hsmall := by
  obtain ⟨s,hs,hground⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨s,hs,?_⟩
  intro g hg
  obtain ⟨he,hg1,hsmall,_⟩ := hground g hg
  exact ⟨he,hg1,hsmall,convergence_at_energy _ he g hg1 hsmall⟩

end WeakCoupling.Cutoff.Inverse
