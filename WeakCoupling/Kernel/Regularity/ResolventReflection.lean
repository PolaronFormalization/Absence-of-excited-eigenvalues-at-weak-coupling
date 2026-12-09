module

public import WeakCoupling.Kernel.Regularity.ResolventSymmetry

/-!
# Reflection of auxiliary resolvents

Momentum reflection transports the auxiliary resolvent to the reflected parameter. The proof compares weak equations on the complete energy domain.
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

theorem auxiliaryPhysicalEnergySolution_reflection (f : Hamiltonian.HighSectorSpace n) :
    Symmetry.highEnergyReflection (-p) n (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f) =
      Resolvent.Auxiliary.physicalEnergySolution n e (-p) hn he g hg hs (Symmetry.highSectorReflection n f) := by
  apply shiftedWeak_unique n e (-p) hn he g hg hs
  intro w
  have hr := Symmetry.compressedWeak_reflection g (e-1+(n : ℝ)) (-p) n none
    (Resolvent.Auxiliary.physicalLoad n p f) (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f)
    (physicalEnergySolution_shiftedWeak n e p hn he g hg hs f)
  rw [hr w,physicalEnergySolution_shiftedWeak n e (-p) hn he g hg hs]
  change ⟪Energy.embedding (-p) ((Symmetry.energyReflection (-p)).symm (w : EnergySpace (-(-p)))),
    (f : Fock.Space)⟫_ℂ =
      ⟪Energy.embedding (-(-p)) (w : EnergySpace (-(-p))),Energy.Domains.reflection (f : Fock.Space)⟫_ℂ
  rw [Symmetry.energyReflection_symm_intertwines,Symmetry.fockReflection_inner_flip]

include hn in
theorem auxiliaryResolvent_reflection (f : Hamiltonian.HighSectorSpace n) :
    Energy.Domains.reflection (Resolvent.Auxiliary.resolvent n e p he g hg hs f : Fock.Space) =
      (Resolvent.Auxiliary.resolvent n e (-p) he g hg hs (Symmetry.highSectorReflection n f) : Fock.Space) := by
  have h := congrArg (fun u : Hamiltonian.HighEnergySpace (-(-p)) n =>
    Energy.embedding (-(-p)) (u : EnergySpace (-(-p))))
    (auxiliaryPhysicalEnergySolution_reflection n e p hn he g hg hs f)
  change Energy.embedding (-(-p)) (Symmetry.energyReflection (-p)
    (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f : EnergySpace (-p))) = _ at h
  rw [Symmetry.energyReflection_intertwines] at h
  have hi (t : Fock.Momentum) (u : Hamiltonian.HighSectorSpace n) :
      Energy.embedding (-t) (Resolvent.Auxiliary.physicalEnergySolution n e t hn he g hg hs u : EnergySpace (-t)) =
        (Resolvent.Auxiliary.resolvent n e t he g hg hs u : Fock.Space) :=
    congrArg (fun v : Hamiltonian.HighSectorSpace n => (v : Fock.Space))
      (Resolvent.Auxiliary.resolvent_solution_embedding n e t hn he g hg hs u)
  rw [hi p f,hi (-p) (Symmetry.highSectorReflection n f)] at h
  exact h

include hn in
theorem auxiliaryExtendedResolvent_reflection (f : Fock.Space) :
    Energy.Domains.reflection (Resolvent.Auxiliary.extendedResolvent n e p he g hg hs f) =
      Resolvent.Auxiliary.extendedResolvent n e (-p) he g hg hs (Energy.Domains.reflection f) := by
  have hp : Symmetry.highSectorReflection n (Hamiltonian.highSectorProject n f) = Hamiltonian.highSectorProject n (Energy.Domains.reflection f) := by
    apply Subtype.ext
    exact Symmetry.fockReflection_highProjection n f
  change Energy.Domains.reflection (Resolvent.Auxiliary.resolvent n e p he g hg hs (Hamiltonian.highSectorProject n f) : Fock.Space) = _
  rw [auxiliaryResolvent_reflection n e p hn he g hg hs,hp]
  rfl

end WeakCoupling.Kernel.Regularity
