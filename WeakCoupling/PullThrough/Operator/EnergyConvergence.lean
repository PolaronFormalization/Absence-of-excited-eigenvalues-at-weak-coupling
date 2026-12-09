module

public import WeakCoupling.Cutoff.Convergence.PhysicalResolvent
public import WeakCoupling.Resolvent.Auxiliary.PhysicalResolvent

/-!
# Energy-space limits of the left side

For a regular physical source, the left side of the cutoff pull-through identity
converges in the energy space. Its source is represented by the adjoint of the energy
embedding.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Operator

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def cutoffEnergyVector (F : Hamiltonian.HighSectorSpace n) (Lambda : Analysis.PositiveCutoff) :
    Hamiltonian.HighEnergySpace (-p) n :=
  Cutoff.Inverse.referenceInverse n e p p hn he g hg hs Lambda ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint F)

def energyVector (F : Hamiltonian.HighSectorSpace n) : Hamiltonian.HighEnergySpace (-p) n :=
  Cutoff.Inverse.singularReferenceInverse n e p p hn he g hg hs ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint F)

theorem cutoffEnergyVector_physical (F : Hamiltonian.HighSectorSpace n) (Lambda : Analysis.PositiveCutoff) :
    Hamiltonian.highEnergyEmbedding (-p) n (cutoffEnergyVector n e p hn he g hg hs F Lambda)=
      Cutoff.Inverse.resolvent n e p he Lambda g hg hs F := by
  have h := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T F)
    (Cutoff.Convergence.referenceInverse_physical n e p p hn he g hg hs Lambda)
  exact h

theorem energyVector_physical (F : Hamiltonian.HighSectorSpace n) :
    Hamiltonian.highEnergyEmbedding (-p) n (energyVector n e p hn he g hg hs F)=
      Resolvent.Auxiliary.resolvent n e p he g hg hs F := by
  have h := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T F)
    (Cutoff.Convergence.singularReferenceInverse_physical n e p p hn he g hg hs)
  exact h

theorem energyVector_eq_solution (F : Hamiltonian.HighSectorSpace n) :
    energyVector n e p hn he g hg hs F=Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs F := by
  apply Hamiltonian.highEnergyEmbedding_injective (-p) n
  rw [energyVector_physical,Resolvent.Auxiliary.resolvent_solution_embedding]

theorem cutoffEnergyVector_tendsto (F : Hamiltonian.HighSectorSpace n) :
    Tendsto (cutoffEnergyVector n e p hn he g hg hs F) atTop
      (𝓝 (energyVector n e p hn he g hg hs F)) := by
  have hQ := (Cutoff.Inverse.referenceInverse_uniform_on_bounded n e p hn he g hg hs ({p} : Set Fock.Momentum)
    (isCompact_singleton : IsCompact ({p} : Set Fock.Momentum)).isBounded).tendsto_at (Set.mem_singleton p)
  exact ((ContinuousLinearMap.apply ℂ (Hamiltonian.HighEnergySpace (-p) n)
    ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint F)).continuous.tendsto
      (Cutoff.Inverse.singularReferenceInverse n e p p hn he g hg hs)).comp hQ

end WeakCoupling.PullThrough.Operator
