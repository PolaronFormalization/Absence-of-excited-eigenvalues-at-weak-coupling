module

public import WeakCoupling.GroundState.VacuumDecomposition
public import MathPhys.Analysis.Forms.Schur
public import WeakCoupling.Analysis.Forms.Resolvent

/-!
# Energy Split

The bounded direct-sum energy coordinates for vacuum Schur elimination. The scalar
coordinate retains its usual complex norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.GroundState

def energyJoin (P : Fock.Momentum) : (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ] EnergySpace P :=
  (ContinuousLinearMap.toSpanSingleton ℂ (Interaction.vacuumEnergyLift P)).comp (.fst ℂ ℂ (Hamiltonian.HighEnergySpace P 1)) +
    (Hamiltonian.HighEnergySpace P 1).subtypeL.comp (.snd ℂ ℂ (Hamiltonian.HighEnergySpace P 1))

def energySplit (P : Fock.Momentum) : EnergySpace P →L[ℂ] (ℂ × Hamiltonian.HighEnergySpace P 1) :=
  (vacuumCoefficient.comp (Energy.embedding P)).prod (Hamiltonian.highEnergyProject P 1)

theorem energyJoin_apply (P : Fock.Momentum) (z : ℂ × Hamiltonian.HighEnergySpace P 1) :
    energyJoin P z = z.1 • Interaction.vacuumEnergyLift P + (z.2 : EnergySpace P) := rfl

theorem energySplit_apply (P : Fock.Momentum) (u : EnergySpace P) :
    energySplit P u = (vacuumCoefficient (Energy.embedding P u),Hamiltonian.highEnergyProject P 1 u) := rfl

theorem energyJoin_split (P : Fock.Momentum) (u : EnergySpace P) :
    energyJoin P (energySplit P u) = u :=
  energy_vacuum_high_decomposition P u

theorem vacuumCoefficient_vacuumEnergyLift (P : Fock.Momentum) :
    vacuumCoefficient (Energy.embedding P (Interaction.vacuumEnergyLift P)) = 1 := by
  rw [Interaction.vacuumEnergyLift_embedding,vacuumCoefficient_apply,Fock.vacuum_zero]

theorem vacuumCoefficient_highEnergy (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 1) :
    vacuumCoefficient (Energy.embedding P (u : EnergySpace P)) = 0 := by
  rw [vacuumCoefficient_apply]
  exact vacuumEnergyLift_high_coefficient P u

theorem energyJoin_injective (P : Fock.Momentum) : Function.Injective (energyJoin P) := by
  intro x y h
  have hc := congrArg (fun u => vacuumCoefficient (Energy.embedding P u)) h
  simp only [energyJoin_apply,map_add,map_smul,vacuumCoefficient_vacuumEnergyLift,
    vacuumCoefficient_highEnergy,smul_eq_mul,mul_one,add_zero] at hc
  apply Prod.ext hc
  apply Subtype.ext
  have hh := h
  rw [energyJoin_apply,energyJoin_apply,hc] at hh
  exact add_left_cancel hh

theorem energySplit_join (P : Fock.Momentum) (z : ℂ × Hamiltonian.HighEnergySpace P 1) :
    energySplit P (energyJoin P z) = z := by
  apply energyJoin_injective P
  exact energyJoin_split P (energyJoin P z)

end WeakCoupling.GroundState
