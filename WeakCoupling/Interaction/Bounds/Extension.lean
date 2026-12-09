module

public import WeakCoupling.Interaction.Bounds.CoreForms

/-!
# Extension

Extension from the bounded-momentum core in the energy norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction.Bounds

theorem freeEnergy_embedding_continuous (P : Fock.Momentum) :
    Continuous (fun x : EnergySpace P => Energy.freeEnergy P (Energy.embedding P x)) := by
  have he (x : EnergySpace P) : Energy.freeEnergy P (Energy.embedding P x) =
      ‖x‖ ^ 2 - ‖Energy.embedding P x‖ ^ 2 := by
    have h := Energy.embedding_norm_identity P x
    linarith
  simp_rw [he]
  exact (continuous_norm.pow 2).sub ((Energy.embedding P).continuous.norm.pow 2)

theorem boundedForm_core_diagonal_extension (P : Fock.Momentum)
    (a : MathPhys.BoundedForm (EnergySpace P))
    (b : EnergySpace P → ℝ) (hb : Continuous b)
    (h : ∀ u : Fock.Core.domain,
      ‖a (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤ b (Fock.Core.energyLift P u)) :
    ∀ x : EnergySpace P, ‖a x x‖ ≤ b x := by
  have ha : Continuous (fun x : EnergySpace P => a x x) :=
    a.continuous.comp (continuous_id.prodMk continuous_id)
  intro x
  exact (Fock.Core.energyLift_denseRange P).induction_on x (isClosed_le ha.norm hb) h

theorem numberRoot_energy_continuous (P : Fock.Momentum) :
    Continuous (fun x : EnergySpace P =>
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
        (Fock.numberFormRootInput (Energy.numberCoordinates P x))‖ ^ 2) := by
  have he (x : EnergySpace P) :
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
        (Fock.numberFormRootInput (Energy.numberCoordinates P x))‖ ^ 2 =
      ‖Energy.numberCoordinates P x‖ ^ 2 - ‖Energy.embedding P x‖ ^ 2 := by
    have h := Fock.numberForm_norm_identity (Energy.numberCoordinates P x)
    rw [Energy.numberCoordinates_intertwines] at h
    linarith
  simp_rw [he]
  exact ((Energy.numberCoordinates P).continuous.norm.pow 2).sub
    ((Energy.embedding P).continuous.norm.pow 2)

end WeakCoupling.Interaction.Bounds
