module

public import WeakCoupling.Fock.SmearedFields
public import WeakCoupling.Interaction.FormFactor
public import WeakCoupling.Energy.Number
public import WeakCoupling.Analysis.Forms.MixedBounds

/-!
# Forms

Cutoff fields define continuous sesquilinear forms on the free energy space. Their
physical pairings and Hermitian symmetry are established here.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Interaction

theorem fieldRestriction_pairing (f : Fock.OneParticleSpace) (w u : Fock.NumberFormSpace) :
    ⟪Fock.numberFormEmbedding w,Fock.Field.fieldRestriction f u⟫_ℂ =
      ⟪Fock.Field.fieldRestriction f w,Fock.numberFormEmbedding u⟫_ℂ := by
  rw [Fock.Field.fieldRestriction_eq_ordinaryField, Fock.Field.fieldRestriction_eq_ordinaryField]
  exact (Fock.initialSmearedField_symmetric f (Fock.numberFormRootInput w) (Fock.numberFormRootInput u)).symm

theorem fieldRestriction_bound (f : Fock.OneParticleSpace) (u : Fock.NumberFormSpace) :
    ‖Fock.Field.fieldRestriction f u‖ ≤ 2 * ‖f‖ * ‖u‖ := by
  have ha : ‖Fock.Field.annihilationRestriction f u‖ ≤ ‖f‖ * ‖u‖ :=
    ((Fock.Field.annihilationRestriction f).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (Fock.Field.annihilationRestriction_opNorm f) (norm_nonneg u))
  have hc : ‖Fock.Field.creationRestriction f u‖ ≤ ‖f‖ * ‖u‖ :=
    ((Fock.Field.creationRestriction f).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (Fock.Field.creationRestriction_opNorm f) (norm_nonneg u))
  change ‖Fock.Field.annihilationRestriction f u + Fock.Field.creationRestriction f u‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add ha hc).trans_eq (by ring))

def smearedField (P : Fock.Momentum) (f : Fock.OneParticleSpace) : EnergySpace P →L[ℂ] Fock.Space :=
  (Fock.Field.fieldRestriction f).comp (Energy.numberCoordinates P)

theorem smearedField_bound (P : Fock.Momentum) (f : Fock.OneParticleSpace) (u : EnergySpace P) :
    ‖smearedField P f u‖ ≤ 2 * ‖f‖ * ‖u‖ :=
  (fieldRestriction_bound f (Energy.numberCoordinates P u)).trans
    (mul_le_mul_of_nonneg_left (Energy.numberCoordinates_norm_le P u) (by positivity))

def smearedPairing (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    MathPhys.Form (EnergySpace P) :=
  ((innerₛₗ ℂ).comp (Energy.embedding P).toLinearMap).compl₂ (smearedField P f).toLinearMap

theorem smearedPairing_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace) (w u : EnergySpace P) :
    smearedPairing P f w u = ⟪Energy.embedding P w,smearedField P f u⟫_ℂ := rfl

theorem smearedPairing_hermitian (P : Fock.Momentum) (f : Fock.OneParticleSpace) (w u : EnergySpace P) :
    smearedPairing P f w u = star (smearedPairing P f u w) := by
  have h := fieldRestriction_pairing f (Energy.numberCoordinates P w) (Energy.numberCoordinates P u)
  rw [Energy.numberCoordinates_intertwines, Energy.numberCoordinates_intertwines] at h
  change ⟪Energy.embedding P w,smearedField P f u⟫_ℂ =
    ⟪smearedField P f w,Energy.embedding P u⟫_ℂ at h
  change ⟪Energy.embedding P w,smearedField P f u⟫_ℂ =
    star ⟪Energy.embedding P u,smearedField P f w⟫_ℂ
  exact h.trans (by
    simpa only [Complex.star_def] using
      (inner_conj_symm (smearedField P f w) (Energy.embedding P u)).symm)

theorem smearedPairing_mixed_bound (P : Fock.Momentum) (f : Fock.OneParticleSpace) (w u : EnergySpace P) :
    ‖smearedPairing P f w u‖ ≤ (2 * ‖f‖) * ‖w‖ * ‖u‖ := by
  rw [smearedPairing_apply]
  calc
    ‖⟪Energy.embedding P w,smearedField P f u⟫_ℂ‖ ≤
      ‖Energy.embedding P w‖ * ‖smearedField P f u‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (2 * ‖f‖ * ‖u‖) := by
      have hj : ‖Energy.embedding P w‖ ≤ ‖w‖ :=
        ((Energy.embedding P).le_opNorm w).trans (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (Energy.embedding_opNorm P) (norm_nonneg w))
      exact mul_le_mul hj (smearedField_bound P f u) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

def smearedForm (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    MathPhys.BoundedForm (EnergySpace P) :=
  MathPhys.Form.toBounded (smearedPairing P f)
    (by positivity : 0 ≤ 2 * ‖f‖) (smearedPairing_mixed_bound P f)

theorem smearedForm_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace) (w u : EnergySpace P) :
    smearedForm P f w u = smearedPairing P f w u := rfl

def cutoffForm (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) :
    MathPhys.BoundedForm (EnergySpace P) :=
  smearedForm P (cutoffFormFactorL2 g Λ hΛ)

theorem cutoffForm_apply (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) (w u : EnergySpace P) :
    cutoffForm g Λ hΛ P w u =
      ⟪Energy.embedding P w, Fock.initialSmearedField (cutoffFormFactorL2 g Λ hΛ)
        (Fock.numberFormRootInput (Energy.numberCoordinates P u))⟫_ℂ := by
  change smearedPairing P (cutoffFormFactorL2 g Λ hΛ) w u = _
  rw [smearedPairing_apply]
  exact congrArg (fun z : Fock.Space => ⟪Energy.embedding P w,z⟫_ℂ)
    (Fock.Field.fieldRestriction_eq_ordinaryField
      (cutoffFormFactorL2 g Λ hΛ) (Energy.numberCoordinates P u))

theorem cutoffForm_hermitian (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) (w u : EnergySpace P) :
    cutoffForm g Λ hΛ P w u = star (cutoffForm g Λ hΛ P u w) :=
  smearedPairing_hermitian P (cutoffFormFactorL2 g Λ hΛ) w u

end WeakCoupling.Interaction