module

public import WeakCoupling.Feshbach.Coupling
public import WeakCoupling.Cutoff.Inverse.CutoffMixed

/-!
# The cutoff one-to-high coupling in energy space

The regularized one-to-high coupling is represented as a continuous source functional
and its Riesz vector. Its norm and cutoff-tail bounds give convergence to the singular
coupling in the energy-space operator norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

def couplingLoad (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (f : Energy.OneParticleSpace P) :
    Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P 2) :=
  ((Interaction.cutoffForm g Λ.val Λ.property P).flip (Feshbach.energyLift P f)).comp (Hamiltonian.HighEnergySpace P 2).subtypeL

theorem couplingLoad_apply (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    couplingLoad g P Λ f w = Interaction.cutoffForm g Λ.val Λ.property P w (Feshbach.energyLift P f) := rfl

def coupling (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    Energy.OneParticleSpace P →L[ℂ] Hamiltonian.HighEnergySpace P 2 :=
  (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint.comp
    ((Analysis.Forms.formRepresentative (Interaction.cutoffForm g Λ.val Λ.property P)).comp (Feshbach.energyLift P))

theorem coupling_spec (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    ⟪w,coupling g P Λ f⟫_ℂ = couplingLoad g P Λ f w := by
  rw [coupling,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint_inner_right]
  exact (Analysis.Forms.formRepresentative_spec (Interaction.cutoffForm g Λ.val Λ.property P) w (Feshbach.energyLift P f)).symm

theorem coupling_eq_loadRiesz (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (f : Energy.OneParticleSpace P) :
    coupling g P Λ f = Analysis.Forms.loadRiesz (couplingLoad g P Λ f) := by
  apply Analysis.Forms.loadRiesz_unique
  intro w
  exact (coupling_spec g P Λ f w).symm

theorem couplingLoad_norm_le (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (hg : |g| ≤ 1)
    (f : Energy.OneParticleSpace P) :
    ‖couplingLoad g P Λ f‖ ≤ Real.sqrt 2 * Interaction.mixedConstant * |g| * ‖f‖ := by
  have hc := Interaction.mixedConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [couplingLoad_apply]
  have h := interaction_mixed_small g Λ.val Λ.property P (w : EnergySpace P) (Feshbach.energyLift P f) hg
  calc
    _ ≤ Interaction.mixedConstant * |g| * ‖w‖ * ‖Feshbach.energyLift P f‖ := h
    _ ≤ Interaction.mixedConstant * |g| * ‖w‖ * (Real.sqrt 2 * ‖f‖) :=
      mul_le_mul_of_nonneg_left (Feshbach.energyLift_norm_le P f) (by positivity)
    _ = _ := by ring

theorem coupling_norm_le (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (hg : |g| ≤ 1) :
    ‖coupling g P Λ‖ ≤ Real.sqrt 2 * Interaction.mixedConstant * |g| := by
  have hc := Interaction.mixedConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [coupling_eq_loadRiesz,Analysis.Forms.loadRiesz_norm]
  exact couplingLoad_norm_le g P Λ hg f

theorem couplingLoad_error (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (hΛ : 1 ≤ Λ.val) (f : Energy.OneParticleSpace P) :
    ‖couplingLoad g P Λ f - Feshbach.couplingLoad g P f‖ ≤
      (Real.sqrt 2*Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val)*‖f‖ := by
  have hc := Interaction.LiebYamazaki.tailConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h := Interaction.singular_cutoff_error g Λ.val hΛ P (w : EnergySpace P) (Feshbach.energyLift P f)
  have hd : ‖(couplingLoad g P Λ f-Feshbach.couplingLoad g P f) w‖ =
      ‖(Interaction.form g P-Interaction.cutoffForm g Λ.val Λ.property P) w (Feshbach.energyLift P f)‖ := by
    change ‖Interaction.cutoffForm g Λ.val Λ.property P w (Feshbach.energyLift P f)-
      Interaction.form g P w (Feshbach.energyLift P f)‖ =
      ‖Interaction.form g P w (Feshbach.energyLift P f)-
        Interaction.cutoffForm g Λ.val Λ.property P w (Feshbach.energyLift P f)‖
    exact norm_sub_rev _ _
  rw [hd]
  calc
    _ ≤ (Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val)*‖w‖*‖Feshbach.energyLift P f‖ := h
    _ ≤ (Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val)*‖w‖*(Real.sqrt 2*‖f‖) :=
      mul_le_mul_of_nonneg_left (Feshbach.energyLift_norm_le P f) (by positivity)
    _ = _ := by ring

theorem coupling_error (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (hΛ : 1 ≤ Λ.val) :
    ‖coupling g P Λ-Feshbach.coupling g P‖ ≤
      Real.sqrt 2*Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val := by
  have hc := Interaction.LiebYamazaki.tailConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖coupling g P Λ f-Feshbach.coupling g P f‖ ≤ _
  rw [coupling_eq_loadRiesz,Feshbach.coupling_eq_loadRiesz]
  have hm := (Analysis.Forms.loadRieszLinearIsometry (V := Hamiltonian.HighEnergySpace P 2)).map_sub
    (couplingLoad g P Λ f) (Feshbach.couplingLoad g P f)
  change Analysis.Forms.loadRiesz (couplingLoad g P Λ f-Feshbach.couplingLoad g P f) =
    Analysis.Forms.loadRiesz (couplingLoad g P Λ f)-Analysis.Forms.loadRiesz (Feshbach.couplingLoad g P f) at hm
  rw [←hm,Analysis.Forms.loadRiesz_norm]
  exact couplingLoad_error g P Λ hΛ f

end WeakCoupling.Cutoff.Inverse
