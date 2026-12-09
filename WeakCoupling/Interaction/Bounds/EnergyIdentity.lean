module

public import WeakCoupling.Interaction.Bounds.KineticAssembly
public import WeakCoupling.Interaction.Bounds.KineticIdentity
public import WeakCoupling.Interaction.Bounds.Extension

/-!
# Energy Identity

Exact full form-domain kinetic and number energy decomposition.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.Bounds

def energyKineticNorm (P : Fock.Momentum) (x : EnergySpace P) : ℝ :=
  Real.sqrt (∑ a : Fin 3, ‖energyKineticComponent P a x‖^2)

theorem energyKineticSum_continuous (P : Fock.Momentum) :
    Continuous (fun x : EnergySpace P => ∑ a : Fin 3, ‖energyKineticComponent P a x‖^2) :=
  continuous_finsetSum Finset.univ (fun a _ => (energyKineticComponent P a).continuous.norm.pow 2)

theorem energyKineticNorm_continuous (P : Fock.Momentum) : Continuous (energyKineticNorm P) :=
  Real.continuous_sqrt.comp (energyKineticSum_continuous P)

theorem energyKineticNorm_sq (P : Fock.Momentum) (x : EnergySpace P) :
    energyKineticNorm P x ^ 2 = ∑ a : Fin 3, ‖energyKineticComponent P a x‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem energyKineticNorm_core (P : Fock.Momentum) (u : Fock.Core.domain) :
    energyKineticNorm P (Fock.Core.energyLift P u) = Real.sqrt (∑ a : Fin 3, ‖coreKineticComponent P a u‖^2) := by
  unfold energyKineticNorm
  simp_rw [energyKineticComponent_core]

theorem energyKineticNumber_identity (P : Fock.Momentum) (x : EnergySpace P) :
    (∑ a : Fin 3, ‖energyKineticComponent P a x‖^2) +
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput (Energy.numberCoordinates P x))‖^2 =
        Energy.freeEnergy P (Energy.embedding P x) := by
  have hc : IsClosed {y : EnergySpace P |
      (∑ a : Fin 3, ‖energyKineticComponent P a y‖^2) +
        ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput (Energy.numberCoordinates P y))‖^2 =
          Energy.freeEnergy P (Energy.embedding P y)} :=
    isClosed_eq ((energyKineticSum_continuous P).add (numberRoot_energy_continuous P))
      (freeEnergy_embedding_continuous P)
  exact (Fock.Core.energyLift_denseRange P).induction_on x hc (fun u => by
    simp_rw [energyKineticComponent_core,coreEnergyNumberCoordinates_eq,Fock.Core.energyLift_embedding]
    exact coreKineticNumber_identity P u)

theorem energyKineticNorm_number_identity (P : Fock.Momentum) (x : EnergySpace P) :
    energyKineticNorm P x ^ 2 +
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput (Energy.numberCoordinates P x))‖^2 =
        Energy.freeEnergy P (Energy.embedding P x) := by
  rw [energyKineticNorm_sq]
  exact energyKineticNumber_identity P x

theorem numberForm_shiftedRoot_norm (x : Fock.NumberFormSpace) :
    ‖Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
      (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity) (Fock.numberFormRootInput x))‖ = ‖x‖ := by
  have h := congrArg (fun y : Fock.NumberFormSpace => ‖y‖) (Fock.numberFormGraph.product_embedding x)
  exact h

end WeakCoupling.Interaction.Bounds
