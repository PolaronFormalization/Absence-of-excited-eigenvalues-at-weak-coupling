module

public import WeakCoupling.Hamiltonian.Action

/-!
# Closedness

The shifted form norm is complete and has the original physical form domain;
semiboundedness holds for every real coupling.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction

theorem fiberShiftedForm_complete (g : ℝ) (P : Fock.Momentum) :
    CompleteSpace (MathPhys.CoerciveForm.EnergySpace (Hamiltonian.form g P none)) := inferInstance

theorem fiberShiftedForm_norm_sq (g : ℝ) (P : Fock.Momentum) (x : EnergySpace P) :
    ‖(MathPhys.CoerciveForm.energyCoordinates (Hamiltonian.form g P none)).symm x‖^2 =
      ((Hamiltonian.form g P none).form x x).re + (globalRemainder g+1)*‖Energy.embedding P x‖^2 := by
  have h := Analysis.energy_norm_sq (Hamiltonian.form g P none)
    ((MathPhys.CoerciveForm.energyCoordinates (Hamiltonian.form g P none)).symm x)
  rw [LinearEquiv.apply_symm_apply,Analysis.energyForm_diagonal_re] at h
  exact h

theorem fiberForm_completion_range (g : ℝ) (P : Fock.Momentum) :
    Set.range (Analysis.completedEnergyEmbedding (Hamiltonian.form g P none)) =
      Set.range (Energy.embedding P) :=
  Analysis.completedEnergyEmbedding_range (Hamiltonian.form g P none)

theorem fiberForm_semibounded (g : ℝ) (P : Fock.Momentum) (x : EnergySpace P) :
    -(globalRemainder g)*‖Energy.embedding P x‖^2 ≤ ((Hamiltonian.form g P none).form x x).re := by
  have hd := Analysis.uniformLimitForm_diagonal (fiberUniformData g P) x
  change ‖form g P x x‖ ≤
    (1/2 : ℝ)*(Energy.Domains.freeForm P x x).re + globalRemainder g*‖Energy.embedding P x‖^2 at hd
  have hl := neg_le_of_abs_le ((Complex.abs_re_le_norm (form g P x x)).trans hd)
  have hn : 0 ≤ (Energy.Domains.freeForm P x x).re := by
    rw [Energy.Domains.freeForm_physical_energy]
    exact freeEnergy_nonneg P _
  rw [Hamiltonian.form_singular_apply,Complex.add_re]
  linarith

theorem fiberHamiltonian_semibounded (g : ℝ) (P : Fock.Momentum) (u : (hamiltonian g P).domain) :
    -(globalRemainder g)*‖(u : Fock.Space)‖^2 ≤
      (⟪(u : Fock.Space),hamiltonian g P u⟫_ℂ).re := by
  have h := fiberForm_semibounded g P (Hamiltonian.formCoordinate g P u)
  rw [Hamiltonian.formCoordinate_embedding] at h
  have he := Hamiltonian.form_identity g P u (Hamiltonian.formCoordinate g P u)
  rw [Hamiltonian.formCoordinate_embedding] at he
  rw [Hamiltonian.form_singular_apply] at h
  exact h.trans_eq (congrArg Complex.re he)

end WeakCoupling.Interaction
