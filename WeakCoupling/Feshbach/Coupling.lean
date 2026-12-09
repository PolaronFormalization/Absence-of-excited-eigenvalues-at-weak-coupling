module

public import WeakCoupling.Feshbach.InverseOrder
public import WeakCoupling.Interaction.Closedness
public import WeakCoupling.Interaction.SmallCoupling
public import WeakCoupling.Interaction.VacuumColumn
public import WeakCoupling.Interaction.SectorSelection
public import WeakCoupling.Hamiltonian.Uniqueness
public import WeakCoupling.Hamiltonian.CompressionAction
public import WeakCoupling.Symmetry.IndexedGraph
public import WeakCoupling.Energy.OneParticle

/-!
# Coupling

The one-phonon Schur construction off-diagonal source, in the isolated one-particle
energy norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def energyLift (P : Fock.Momentum) : Energy.OneParticleSpace P →L[ℂ] EnergySpace P :=
  (Energy.oneParticleInheritedFockLift P).comp (Energy.isolatedToInherited P)

theorem energyLift_physical (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Energy.embedding P (energyLift P f) = Fock.oneParticleInclusion (Energy.oneParticleEmbedding P f) := by
  simp only [energyLift,ContinuousLinearMap.comp_apply,
    Energy.oneParticleInheritedFockLift_intertwines,Energy.isolatedToInherited_intertwines]

theorem energyLift_norm_le (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    ‖energyLift P f‖ ≤ Real.sqrt 2 * ‖f‖ := by
  change ‖Energy.oneParticleInheritedFockLift P (Energy.isolatedToInherited P f)‖ ≤ _
  rw [Energy.oneParticleInheritedFockLift_norm]
  exact ((Energy.isolatedToInherited P).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (Energy.isolatedToInherited_norm P) (norm_nonneg f))

def couplingLoad (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P 2) :=
  ((Interaction.form g P).flip (energyLift P f)).comp (Hamiltonian.HighEnergySpace P 2).subtypeL

theorem couplingLoad_apply (g : ℝ) (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    couplingLoad g P f w = Interaction.form g P w (energyLift P f) := rfl

def coupling (g : ℝ) (P : Fock.Momentum) :
    Energy.OneParticleSpace P →L[ℂ] Hamiltonian.HighEnergySpace P 2 :=
  (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint.comp
    ((Analysis.Forms.formRepresentative (Interaction.form g P)).comp (energyLift P))

theorem coupling_spec (g : ℝ) (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    ⟪w,coupling g P f⟫_ℂ = couplingLoad g P f w := by
  rw [coupling,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint_inner_right]
  exact (Analysis.Forms.formRepresentative_spec (Interaction.form g P) w (energyLift P f)).symm

theorem coupling_eq_loadRiesz (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    coupling g P f = Analysis.Forms.loadRiesz (couplingLoad g P f) := by
  apply Analysis.Forms.loadRiesz_unique
  intro w
  exact (coupling_spec g P f w).symm

theorem couplingLoad_norm_le (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1)
    (f : Energy.OneParticleSpace P) :
    ‖couplingLoad g P f‖ ≤ Real.sqrt 2 * Interaction.mixedConstant * |g| * ‖f‖ := by
  have hc := Interaction.mixedConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [couplingLoad_apply]
  have h := Interaction.form_mixed_small g P (w : EnergySpace P) (energyLift P f) hg
  calc
    _ ≤ Interaction.mixedConstant * |g| * ‖w‖ * ‖energyLift P f‖ := h
    _ ≤ Interaction.mixedConstant * |g| * ‖w‖ * (Real.sqrt 2 * ‖f‖) :=
      mul_le_mul_of_nonneg_left (energyLift_norm_le P f) (by positivity)
    _ = _ := by ring

theorem coupling_norm_le (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1) :
    ‖coupling g P‖ ≤ Real.sqrt 2 * Interaction.mixedConstant * |g| := by
  have hc := Interaction.mixedConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [coupling_eq_loadRiesz,Analysis.Forms.loadRiesz_norm]
  exact couplingLoad_norm_le g P hg f

end WeakCoupling.Feshbach
