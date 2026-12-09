module

public import WeakCoupling.Symmetry.Creation
public import WeakCoupling.Symmetry.CutoffFactors
public import WeakCoupling.Interaction.Limit

/-!
# Forms

Reality and reflection of the finite forms and their constructed norm limits.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace WeakCoupling.Symmetry

theorem fieldRestriction_conjugation (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.fieldRestriction (_root_.Fock.oneParticleConjugation f) (numberConjugation x) =
      Energy.Domains.conjugation (Fock.Field.fieldRestriction f x) := by
  change Fock.Field.annihilationRestriction _ _ + Fock.Field.creationRestriction _ _ =
    Energy.Domains.conjugation (Fock.Field.annihilationRestriction f x + Fock.Field.creationRestriction f x)
  rw [annihilationRestriction_conjugation, creationRestriction_conjugation, Energy.Domains.conjugation_add]

theorem fieldRestriction_reflection (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.fieldRestriction (reflectOnePhonon f) (numberReflection x) =
      Energy.Domains.reflection (Fock.Field.fieldRestriction f x) := by
  change Fock.Field.annihilationRestriction _ _ + Fock.Field.creationRestriction _ _ =
    Energy.Domains.reflection (Fock.Field.annihilationRestriction f x + Fock.Field.creationRestriction f x)
  rw [annihilationRestriction_reflection, creationRestriction_reflection, map_add]

theorem cutoffField_conjugation (g Λ : ℝ) (hΛ : 0 < Λ) (x : Fock.NumberFormSpace) :
    Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ) (numberConjugation x) =
      Energy.Domains.conjugation (Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ) x) := by
  simpa only [cutoffFormFactorL2_conjugation] using
    fieldRestriction_conjugation (Interaction.cutoffFormFactorL2 g Λ hΛ) x

theorem cutoffField_reflection (g Λ : ℝ) (hΛ : 0 < Λ) (x : Fock.NumberFormSpace) :
    Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ) (numberReflection x) =
      Energy.Domains.reflection (Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ) x) := by
  simpa only [cutoffFormFactorL2_reflection] using
    fieldRestriction_reflection (Interaction.cutoffFormFactorL2 g Λ hΛ) x

theorem cutoffInteraction_conjugation (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) (w u : EnergySpace P) :
    Interaction.cutoffForm g Λ hΛ P (energyConjugation P w) (energyConjugation P u) =
      (starRingEnd ℂ) (Interaction.cutoffForm g Λ hΛ P w u) := by
  change ⟪Energy.embedding P (energyConjugation P w),
      Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ)
        (Energy.numberCoordinates P (energyConjugation P u))⟫_ℂ =
    (starRingEnd ℂ) ⟪Energy.embedding P w,
      Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ) (Energy.numberCoordinates P u)⟫_ℂ
  rw [energyConjugation_intertwines, energyNumberCoordinates_conjugation, cutoffField_conjugation,
    fockConjugation_inner]

theorem cutoffInteraction_reflection (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) (w u : EnergySpace P) :
    Interaction.cutoffForm g Λ hΛ (-P) (energyReflection P w) (energyReflection P u) =
      Interaction.cutoffForm g Λ hΛ P w u := by
  change ⟪Energy.embedding (-P) (energyReflection P w),
      Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ)
        (Energy.numberCoordinates (-P) (energyReflection P u))⟫_ℂ =
    ⟪Energy.embedding P w,
      Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ hΛ) (Energy.numberCoordinates P u)⟫_ℂ
  rw [energyReflection_intertwines, energyNumberCoordinates_reflection, cutoffField_reflection]
  exact Energy.Domains.reflectionEquiv.inner_map_map _ _

theorem singularInteraction_conjugation (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    Interaction.form g P (energyConjugation P w) (energyConjugation P u) =
      (starRingEnd ℂ) (Interaction.form g P w u) := by
  have hJ := Analysis.Forms.boundedForm_eval_tendsto (Interaction.cutoffForm_tendsto g P)
    (energyConjugation P w) (energyConjugation P u)
  have h := Analysis.Forms.boundedForm_eval_tendsto (Interaction.cutoffForm_tendsto g P) w u
  have hstar := (Complex.conjCLE.continuous.tendsto (Interaction.form g P w u)).comp h
  have he : (fun Λ : Analysis.PositiveCutoff =>
      Interaction.cutoffForm g Λ.val Λ.property P (energyConjugation P w) (energyConjugation P u)) =
      (fun Λ : Analysis.PositiveCutoff =>
        (starRingEnd ℂ) (Interaction.cutoffForm g Λ.val Λ.property P w u)) :=
    funext (fun Λ => cutoffInteraction_conjugation g Λ.val Λ.property P w u)
  rw [he] at hJ
  exact tendsto_nhds_unique hJ hstar

theorem singularInteraction_reflection (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    Interaction.form g (-P) (energyReflection P w) (energyReflection P u) =
      Interaction.form g P w u := by
  have hR := Analysis.Forms.boundedForm_eval_tendsto (Interaction.cutoffForm_tendsto g (-P))
    (energyReflection P w) (energyReflection P u)
  have h := Analysis.Forms.boundedForm_eval_tendsto (Interaction.cutoffForm_tendsto g P) w u
  have he : (fun Λ : Analysis.PositiveCutoff =>
      Interaction.cutoffForm g Λ.val Λ.property (-P) (energyReflection P w) (energyReflection P u)) =
      (fun Λ : Analysis.PositiveCutoff => Interaction.cutoffForm g Λ.val Λ.property P w u) :=
    funext (fun Λ => cutoffInteraction_reflection g Λ.val Λ.property P w u)
  rw [he] at hR
  exact tendsto_nhds_unique hR h

end WeakCoupling.Symmetry
