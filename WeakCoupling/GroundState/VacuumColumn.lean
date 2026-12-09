module

public import WeakCoupling.GroundState.Inverse
public import WeakCoupling.Spectrum.Free.Vacuum
public import WeakCoupling.Interaction.VacuumColumn

/-!
# Vacuum Column

The vacuum column of the full singular form. The vacuum is used in the form domain only;
the free operator graph supplies its free column.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem freeForm_vacuum_column (P : Fock.Momentum) (w : EnergySpace P) :
    Energy.Domains.freeForm P w (Interaction.vacuumEnergyLift P) =
      (‖P‖^2 : ℂ) * ⟪Energy.embedding P w,Fock.vacuum⟫_ℂ := by
  obtain ⟨x,hx,hw⟩ := (Energy.Domains.freeOperator_graph_weak_iff P _ _).mp
    (Spectrum.Free.freeFiberOperator_vacuum_graph P)
  have he : x = Interaction.vacuumEnergyLift P :=
    Energy.embedding_injective P (hx.trans (Interaction.vacuumEnergyLift_embedding P).symm)
  rw [he] at hw
  simpa only [inner_smul_right] using hw w

theorem form_vacuum_column (g : ℝ) (P : Fock.Momentum) (w : EnergySpace P) :
    (Hamiltonian.form g P none).form w (Interaction.vacuumEnergyLift P) =
      (‖P‖^2 : ℂ) * ⟪Energy.embedding P w,Fock.vacuum⟫_ℂ + Energy.sourceLoad g P w := by
  rw [Hamiltonian.form_singular_apply,freeForm_vacuum_column,Interaction.form_vacuum_column]

theorem highEnergyEmbedding_vacuum_orthogonal (P : Fock.Momentum) (w : Hamiltonian.HighEnergySpace P 1) :
    ⟪Energy.embedding P (w : EnergySpace P),Fock.vacuum⟫_ℂ = 0 := by
  have hp := (Hamiltonian.highSector_mem_iff 1 (Hamiltonian.highEnergyEmbedding P 1 w)).mp
    (Hamiltonian.highEnergyEmbedding P 1 w).property
  rw [Hamiltonian.highEnergyEmbedding_apply] at hp
  have hz := congrArg (fun u : Fock.Space => u 0) hp
  have hz' : (Energy.embedding P (w : EnergySpace P)) 0 = 0 := by
    simpa only [Fock.highSectorProjection_apply,show ¬1 ≤ (0 : ℕ) by omega,ite_false] using hz.symm
  have hv := Fock.vacuumInclusion_pairing 1 (Energy.embedding P (w : EnergySpace P))
  rw [Fock.vacuumInclusion_one,hz'] at hv
  have hv0 : ⟪Fock.vacuum,Energy.embedding P (w : EnergySpace P)⟫_ℂ = 0 := by
    apply hv.trans
    change ⟪(1 : ℂ),(0 : ℂ)⟫_ℂ = 0
    exact inner_zero_right _
  have hc := inner_conj_symm (𝕜 := ℂ) Fock.vacuum
    (Energy.embedding P (w : EnergySpace P))
  rw [hv0] at hc
  exact (starRingEnd ℂ).injective (hc.trans (map_zero (starRingEnd ℂ)).symm)

theorem form_high_vacuum_column (g : ℝ) (P : Fock.Momentum) (w : Hamiltonian.HighEnergySpace P 1) :
    (Hamiltonian.form g P none).form (w : EnergySpace P) (Interaction.vacuumEnergyLift P) =
      Symmetry.highFiberSourceLoad g P 1 w := by
  rw [form_vacuum_column,highEnergyEmbedding_vacuum_orthogonal,mul_zero,zero_add]
  rfl

end WeakCoupling.GroundState
