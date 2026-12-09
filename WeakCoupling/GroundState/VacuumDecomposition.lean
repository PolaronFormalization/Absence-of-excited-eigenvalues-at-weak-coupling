module

public import WeakCoupling.GroundState.VacuumColumn

/-!
# Vacuum Decomposition

Exact scalar-vacuum and nonvacuum decompositions on the original physical carrier and
its complete energy domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem vacuumInclusion_eq_smul (z : ℂ) :
    Fock.vacuumInclusion z = z • Fock.vacuum := by
  simpa only [smul_eq_mul,mul_one,Fock.vacuumInclusion_one] using
    (Fock.vacuumInclusion.map_smul z (1 : ℂ))

/-- Typed scalar evaluation of the original canonical vacuum sector. -/
def vacuumCoefficient : Fock.Space →L[ℂ] ℂ :=
  lp.evalCLM ℂ Fock.Sector 2 0

theorem vacuumCoefficient_apply (u : Fock.Space) :
    vacuumCoefficient u = u 0 := rfl

theorem fock_vacuum_high_decomposition (u : Fock.Space) :
    Fock.vacuumInclusion (u 0) + Fock.highSectorProjection 1 u = u := by
  apply lp.ext
  funext n
  change lp.single 2 0 (u 0) n + Fock.highSectorProjection 1 u n = u n
  cases n with
  | zero => simp only [lp.single_apply_self,Fock.highSectorProjection_apply,
      show ¬1 ≤ (0 : ℕ) by omega,ite_false,add_zero]
  | succ n => simp only [lp.single_apply_ne 2 0 (u 0) (by omega : n+1 ≠ 0),
      Fock.highSectorProjection_apply,Nat.succ_le_succ (Nat.zero_le n),ite_true,zero_add]

theorem energy_vacuum_high_decomposition (P : Fock.Momentum) (u : EnergySpace P) :
    (vacuumCoefficient (Energy.embedding P u)) • Interaction.vacuumEnergyLift P +
      (Hamiltonian.highEnergyProject P 1 u : EnergySpace P) = u := by
  apply Energy.embedding_injective P
  rw [map_add,map_smul,Interaction.vacuumEnergyLift_embedding]
  change (vacuumCoefficient (Energy.embedding P u)) • Fock.vacuum +
    Energy.embedding P (Energy.highProjection P 1 u) = Energy.embedding P u
  rw [Energy.highProjection_intertwines,← vacuumInclusion_eq_smul,vacuumCoefficient_apply]
  exact fock_vacuum_high_decomposition (Energy.embedding P u)

theorem vacuumEnergyLift_high_coefficient (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 1) :
    (Energy.embedding P (u : EnergySpace P)) 0 = 0 := by
  have hp := (Hamiltonian.highSector_mem_iff 1 (Hamiltonian.highEnergyEmbedding P 1 u)).mp
    (Hamiltonian.highEnergyEmbedding P 1 u).property
  rw [Hamiltonian.highEnergyEmbedding_apply] at hp
  have hz := congrArg (fun v : Fock.Space => v 0) hp
  simpa only [Fock.highSectorProjection_apply,show ¬1 ≤ (0 : ℕ) by omega,ite_false] using hz.symm

end WeakCoupling.GroundState
