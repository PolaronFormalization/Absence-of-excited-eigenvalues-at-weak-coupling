module

public import WeakCoupling.Interaction.Cutoff

/-!
# Low Bound

The low-frequency Lieb–Yamazaki bound on the common form domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction.Bounds

theorem smearedField_diagonal_bound (f : Fock.OneParticleSpace) (u : Fock.NumberFormSpace) :
    ‖⟪Fock.numberFormEmbedding u,Fock.Field.fieldRestriction f u⟫_ℂ‖ ≤
      2 * ‖f‖ * ‖Fock.numberFormEmbedding u‖ *
        ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput u)‖ := by
  have hc : ‖⟪Fock.numberFormEmbedding u,Fock.Field.creationRestriction f u⟫_ℂ‖ =
      ‖⟪Fock.numberFormEmbedding u,Fock.Field.annihilationRestriction f u⟫_ℂ‖ := by
    rw [norm_inner_symm, Fock.smeared_adjoint_pairing]
  have ha : ‖⟪Fock.numberFormEmbedding u,Fock.Field.annihilationRestriction f u⟫_ℂ‖ ≤
      ‖Fock.numberFormEmbedding u‖ * ‖Fock.Field.annihilationRestriction f u‖ :=
    norm_inner_le_norm (Fock.numberFormEmbedding u) (Fock.Field.annihilationRestriction f u)
  have hb := Fock.smeared_operator_annihilation_bound f u
  change ‖⟪Fock.numberFormEmbedding u,Fock.Field.annihilationRestriction f u + Fock.Field.creationRestriction f u⟫_ℂ‖ ≤ _
  rw [inner_add_right]
  calc
    _ ≤ ‖⟪Fock.numberFormEmbedding u,Fock.Field.annihilationRestriction f u⟫_ℂ‖ +
        ‖⟪Fock.numberFormEmbedding u,Fock.Field.creationRestriction f u⟫_ℂ‖ := norm_add_le _ _
    _ ≤ 2 * (‖Fock.numberFormEmbedding u‖ * (‖f‖ *
        ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput u)‖)) := by
      rw [hc]
      have h := ha.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      linarith
    _ = _ := by ring

theorem smearedForm_diagonal_bound (P : Fock.Momentum) (f : Fock.OneParticleSpace) (u : EnergySpace P) :
    ‖Interaction.smearedForm P f u u‖ ≤ 2 * ‖f‖ * ‖Energy.embedding P u‖ *
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
        (Fock.numberFormRootInput (Energy.numberCoordinates P u))‖ := by
  have h := smearedField_diagonal_bound f (Energy.numberCoordinates P u)
  rw [Energy.numberCoordinates_intertwines] at h
  exact h

theorem smearedForm_young (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    (u : EnergySpace P) (theta : ℝ) (htheta : 0 < theta) :
    ‖Interaction.smearedForm P f u u‖ ≤
      theta / 2 * ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
        (Fock.numberFormRootInput (Energy.numberCoordinates P u))‖ ^ 2 +
          (2 / theta) * ‖f‖ ^ 2 * ‖Energy.embedding P u‖ ^ 2 := by
  have hy := two_mul_le_add_mul_sq
    (a := ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
      (Fock.numberFormRootInput (Energy.numberCoordinates P u))‖)
    (b := ‖f‖ * ‖Energy.embedding P u‖) (show 0 < theta/2 by positivity)
  apply (smearedForm_diagonal_bound P f u).trans
  convert hy using 1 <;> field_simp [ne_of_gt htheta]

theorem cutoffForm_low_bound (g R : ℝ) (hR : 0 < R) (P : Fock.Momentum)
    (u : EnergySpace P) (theta : ℝ) (htheta : 0 < theta) :
    ‖Interaction.cutoffForm g R hR P u u‖ ≤
      theta / 2 * ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
        (Fock.numberFormRootInput (Energy.numberCoordinates P u))‖ ^ 2 +
          (14 * Analysis.Measure.unitBallVolume * g^2 * R / theta) * ‖Energy.embedding P u‖ ^ 2 := by
  have h := smearedForm_young P (Interaction.cutoffFormFactorL2 g R hR) u theta htheta
  change ‖Interaction.cutoffForm g R hR P u u‖ ≤ _ at h
  apply h.trans
  apply add_le_add (le_refl _) 
  have hb := mul_le_mul_of_nonneg_left (Interaction.cutoffFormFactorL2_norm_sq g R hR)
    (show 0 ≤ 2/theta by positivity)
  have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Energy.embedding P u‖)
  convert hm using 1 ; ring

end WeakCoupling.Interaction.Bounds
