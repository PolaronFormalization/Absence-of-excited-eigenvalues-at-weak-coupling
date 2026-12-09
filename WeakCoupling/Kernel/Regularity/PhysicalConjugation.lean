module

public import WeakCoupling.Kernel.Regularity.ResolventSymmetry
public import WeakCoupling.Kernel.Construction.KernelDefinitions

/-!
# Conjugation of physical resolvents

Complex conjugation transports the auxiliary physical resolvent. The identity is obtained from the conjugated weak equation and uniqueness of its solution.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

include hn in
theorem auxiliaryResolvent_conjugation (f : Hamiltonian.HighSectorSpace n) :
    Energy.Domains.conjugation (Resolvent.Auxiliary.resolvent n e p he g hg hs f : Fock.Space) =
      (Resolvent.Auxiliary.resolvent n e p he g hg hs (Symmetry.highSectorConjugation n f) : Fock.Space) := by
  have h := congrArg (fun u : Hamiltonian.HighEnergySpace (-p) n =>
    Energy.embedding (-p) (u : EnergySpace (-p)))
    (auxiliaryPhysicalEnergySolution_conjugation n e p hn he g hg hs f)
  change Energy.embedding (-p) (Symmetry.energyConjugation (-p)
    (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f : EnergySpace (-p))) = _ at h
  rw [Symmetry.energyConjugation_intertwines] at h
  have hi (u : Hamiltonian.HighSectorSpace n) :
      Energy.embedding (-p) (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs u : EnergySpace (-p)) =
        (Resolvent.Auxiliary.resolvent n e p he g hg hs u : Fock.Space) :=
    congrArg (fun v : Hamiltonian.HighSectorSpace n => (v : Fock.Space))
      (Resolvent.Auxiliary.resolvent_solution_embedding n e p hn he g hg hs u)
  rw [hi f,hi (Symmetry.highSectorConjugation n f)] at h
  exact h

include hn in
theorem auxiliaryExtendedResolvent_conjugation (f : Fock.Space) :
    Energy.Domains.conjugation (Resolvent.Auxiliary.extendedResolvent n e p he g hg hs f) =
      Resolvent.Auxiliary.extendedResolvent n e p he g hg hs (Energy.Domains.conjugation f) := by
  have hp : Symmetry.highSectorConjugation n (Hamiltonian.highSectorProject n f) =
      Hamiltonian.highSectorProject n (Energy.Domains.conjugation f) := by
    apply Subtype.ext
    exact Symmetry.fockConjugation_highProjection n f
  change Energy.Domains.conjugation (Resolvent.Auxiliary.resolvent n e p he g hg hs (Hamiltonian.highSectorProject n f) : Fock.Space) = _
  rw [auxiliaryResolvent_conjugation n e p hn he g hg hs,hp]
  rfl

end WeakCoupling.Kernel.Regularity
