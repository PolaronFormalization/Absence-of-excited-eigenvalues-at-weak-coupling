module

public import WeakCoupling.Fock.Core.Lifts
public import WeakCoupling.Hamiltonian.Sectors

/-!
# Density in high-sector energy spaces

The bounded-momentum test core is dense in each prescribed high-sector energy space.
This density turns tested residual equations into vector identities.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.PullThrough.Operator

def highEnergyTestCore (P : Fock.Momentum) (m : ℕ) : Submodule ℂ (Hamiltonian.HighEnergySpace P m) :=
  Fock.Core.domain.comap
    ((Energy.embedding P).comp (Hamiltonian.HighEnergySpace P m).subtypeL).toLinearMap

theorem highEnergyTestCore_dense (P : Fock.Momentum) (m : ℕ) :
    Dense (highEnergyTestCore P m : Set (Hamiltonian.HighEnergySpace P m)) := by
  have hs : Function.Surjective (Hamiltonian.highEnergyProject P m) := by
    intro x
    refine ⟨(x : EnergySpace P),?_⟩
    apply Subtype.ext
    exact (Hamiltonian.highEnergy_mem_iff P m x).mp x.property
  have hd := hs.denseRange.comp (Fock.Core.energyLift_denseRange P) (Hamiltonian.highEnergyProject P m).continuous
  have hd' : Dense (Set.range ((Hamiltonian.highEnergyProject P m) ∘ (Fock.Core.energyLift P))) := hd
  apply hd'.mono
  rintro _ ⟨u,rfl⟩
  change Energy.embedding P (Energy.highProjection P m (Fock.Core.energyLift P u)) ∈ Fock.Core.domain
  rw [Energy.highProjection_intertwines,Fock.Core.energyLift_embedding]
  exact Fock.Core.highSectorProjection_mem m u

end WeakCoupling.PullThrough.Operator
