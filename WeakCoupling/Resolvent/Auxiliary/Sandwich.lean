module

public import WeakCoupling.Resolvent.Auxiliary.ComparisonPhysical
public import WeakCoupling.Interaction.SmallCoupling
public import WeakCoupling.Analysis.Forms.Riesz

/-!
# Normalizing the interaction

The energy-valued inverse free weight pulls the singular interaction back to a bounded form on the physical high-sector Hilbert space. Its Riesz representative is Hermitian and has norm bounded by a constant times the coupling magnitude.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

def physicalFreeInverse (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (energyEmbedding n e p he).comp
    (freeInverseEnergy n e p he).toLinearIsometry.toContinuousLinearMap

def energyLift (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] EnergySpace (-p) :=
  (toEnergy n e p he).comp
    (freeInverseEnergy n e p he).toLinearIsometry.toContinuousLinearMap

theorem energyLift_norm_le (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : Hamiltonian.HighSectorSpace n) : ‖energyLift n e p he u‖ ≤ Real.sqrt 3 * ‖u‖ := by
  exact (toEnergy_norm_le n e p he (freeInverseEnergy n e p he u)).trans_eq
    (congrArg (fun a : ℝ => Real.sqrt 3*a) ((freeInverseEnergy n e p he).norm_map u))

theorem energyLift_physical (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (u : Hamiltonian.HighSectorSpace n) :
    Energy.embedding (-p) (energyLift n e p he.2 u) =
      (physicalFreeInverse n e p he.2 u : Fock.Space) := by
  change Energy.embedding (-p) (toEnergy n e p he.2 (freeInverseEnergy n e p he.2 u)) = _
  rw [toEnergy_physical n e p hn he]
  rfl

def interactionForm (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    MathPhys.BoundedForm (Hamiltonian.HighSectorSpace n) :=
  ((ContinuousLinearMap.compL ℂ (Hamiltonian.HighSectorSpace n) (EnergySpace (-p)) ℂ).flip
    (energyLift n e p he)).comp
      ((Interaction.form g (-p)).comp (energyLift n e p he))

theorem interactionForm_apply (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (w u : Hamiltonian.HighSectorSpace n) :
    interactionForm g n e p he w u =
      Interaction.form g (-p) (energyLift n e p he w) (energyLift n e p he u) := rfl

def interactionOperator (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  Analysis.Forms.formRepresentative (interactionForm g n e p he)

def resolventConstant : ℝ := 3*Interaction.mixedConstant

theorem resolventConstant_pos : 0 < resolventConstant :=
  mul_pos (by norm_num) Interaction.mixedConstant_pos

theorem interactionOperator_isSelfAdjoint (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    (interactionOperator g n e p he).adjoint = interactionOperator g n e p he := by
  apply Analysis.Forms.formRepresentative_isSelfAdjoint
  intro w u
  exact Interaction.form_hermitian g (-p) (energyLift n e p he w) (energyLift n e p he u)

theorem interactionOperator_norm_le (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) : ‖interactionOperator g n e p he‖ ≤ resolventConstant* |g| := by
  apply Analysis.Forms.formRepresentative_norm_le _ (mul_nonneg resolventConstant_pos.le (abs_nonneg g))
  intro w u
  rw [interactionForm_apply]
  have h := Interaction.form_mixed_small g (-p) (energyLift n e p he w) (energyLift n e p he u) hg
  have hm := mul_le_mul (energyLift_norm_le n e p he w) (energyLift_norm_le n e p he u)
    (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg w))
  calc
    _ ≤ Interaction.mixedConstant* |g| *‖energyLift n e p he w‖ *‖energyLift n e p he u‖ := h
    _ = (Interaction.mixedConstant* |g|)*(‖energyLift n e p he w‖ *‖energyLift n e p he u‖) := by ring
    _ ≤ (Interaction.mixedConstant* |g|)*((Real.sqrt 3*‖w‖)*(Real.sqrt 3*‖u‖)) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg Interaction.mixedConstant_pos.le (abs_nonneg g))
    _ = resolventConstant* |g| *‖w‖ *‖u‖ := by
      dsimp [resolventConstant]
      calc
        _ = (Real.sqrt 3)^2*Interaction.mixedConstant* |g| *‖w‖ *‖u‖ := by simp only [Submodule.norm_coe]; ring
        _ = _ := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          simp only [Submodule.norm_coe]

end WeakCoupling.Resolvent.Auxiliary
