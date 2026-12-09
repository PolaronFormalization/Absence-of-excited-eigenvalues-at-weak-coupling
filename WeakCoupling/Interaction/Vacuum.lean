module

public import WeakCoupling.Interaction.Limit
public import WeakCoupling.Fock.Core.Selections
public import WeakCoupling.Energy.Source

/-!
# Vacuum

The vacuum belongs to the form domain, and its cutoff interaction column is the one-
phonon source determined by the cutoff form factor.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction

def vacuumCore : Fock.Core.domain := ⟨Fock.vacuum,Fock.Core.vacuum_mem⟩
def vacuumEnergyLift (P : Fock.Momentum) : EnergySpace P := Fock.Core.energyLift P vacuumCore

theorem vacuumEnergyLift_embedding (P : Fock.Momentum) :
    Energy.embedding P (vacuumEnergyLift P) = Fock.vacuum := Fock.Core.energyLift_embedding P vacuumCore

theorem coreNumberLift_vacuum : Fock.Core.numberLift vacuumCore = Fock.numberVacuumLift := by
  apply Fock.numberFormEmbedding_injective
  rw [Fock.Core.numberLift_embedding,Fock.numberFormEmbedding_vacuum]
  rfl

theorem sectorCreation_vacuum (f : Fock.OneParticleSpace) :
    Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) 0 (1 : ℂ) =
      Fock.oneParticleCoordinate f := by
  have h := congrArg (fun z : Fock.kernelFixed (E := ℂ) 1 =>
    (Fock.ordinarySectorKernel 1).symm z)
      (Fock.kernelCreation_vacuum (Fock.scalarSmearingKernel f) (1 : ℂ))
  change Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) 0 (1 : ℂ) =
    Fock.oneParticleCoordinate ((Fock.scalarSmearingKernel f) 1) at h
  simpa only [Fock.scalarSmearingKernel,ContinuousLinearMap.toSpanSingleton_apply_one] using h

theorem creationRestriction_vacuum (f : Fock.OneParticleSpace) :
    Fock.Field.creationRestriction f (Fock.Core.numberLift vacuumCore) = Fock.oneParticleInclusion f := by
  apply lp.ext
  funext n
  rw [Fock.oneParticleInclusion_apply]
  cases n with
  | zero =>
    rw [Fock.Field.creationRestriction_apply,Fock.smearedCreation_zero]
    simp only [lp.single_apply_ne _ _ _ (by decide : (0 : ℕ) ≠ 1)]
  | succ n =>
    rw [Fock.Core.creationRestriction_core_succ]
    change Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
      (Fock.vacuum n) = _
    cases n with
    | zero =>
      rw [Fock.vacuum_zero,lp.single_apply_self]
      exact sectorCreation_vacuum f
    | succ n =>
      rw [Fock.vacuum_succ,map_zero]
      simp only [lp.single_apply_ne _ _ _ (by omega : n+1+1 ≠ 1)]

theorem annihilationRestriction_vacuum (f : Fock.OneParticleSpace) :
    Fock.Field.annihilationRestriction f (Fock.Core.numberLift vacuumCore) = 0 := by
  rw [Fock.Field.annihilationRestriction_eq_contraction,coreNumberLift_vacuum,Fock.annihilationField_vacuum,map_zero]

theorem fieldRestriction_vacuum (f : Fock.OneParticleSpace) :
    Fock.Field.fieldRestriction f (Fock.Core.numberLift vacuumCore) = Fock.oneParticleInclusion f := by
  change Fock.Field.annihilationRestriction f (Fock.Core.numberLift vacuumCore) +
    Fock.Field.creationRestriction f (Fock.Core.numberLift vacuumCore) = _
  rw [annihilationRestriction_vacuum,creationRestriction_vacuum,zero_add]

end WeakCoupling.Interaction
