module

public import WeakCoupling.SelfEnergy.StaticReflection
public import WeakCoupling.Symmetry.CompressedForms

/-!
# Symmetries of the ground source

Conjugation and momentum reflection transport the singular source solution. Uniqueness of the weak solution determines the transformed vector.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Kernel.Regularity

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem auxiliaryGroundSourceEnergy_conjugation :
    Symmetry.highEnergyConjugation (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs) =
      Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs := by
  apply SelfEnergy.groundSourceEnergy_unique e p he g hg hs
  have hx (w : Hamiltonian.HighEnergySpace (-p) 1) :
      (Hamiltonian.compressedForm g (-p) 1 none).form w (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)-
        (e : ℂ)*inner ℂ (Hamiltonian.highEnergyEmbedding (-p) 1 w)
          (Hamiltonian.highEnergyEmbedding (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)) =
        Symmetry.highFiberSourceLoad g (-p) 1 w := Resolvent.Auxiliary.groundSourceEnergy_weak e p he g hg hs w
  have hc := Symmetry.compressedWeak_conjugation g e (-p) 1 none (Symmetry.highFiberSourceLoad g (-p) 1)
    (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs) hx
  intro w
  exact (hc w).trans (Symmetry.highFiberSourceLoad_conjugation g (-p) 1 w)

theorem auxiliaryGroundSourceVector_conjugation :
    Energy.Domains.conjugation (Resolvent.Auxiliary.groundSourceVector e p he g hg hs) =
      Resolvent.Auxiliary.groundSourceVector e p he g hg hs := by
  have h := congrArg (fun u : Hamiltonian.HighEnergySpace (-p) 1 => Energy.embedding (-p) (u : EnergySpace (-p)))
    (auxiliaryGroundSourceEnergy_conjugation e p he g hg hs)
  change Energy.embedding (-p) (Symmetry.energyConjugation (-p)
    (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs : EnergySpace (-p))) = _ at h
  rw [Symmetry.energyConjugation_intertwines] at h
  exact h

theorem auxiliaryGroundSourceVector_reflection :
    Energy.Domains.reflection (Resolvent.Auxiliary.groundSourceVector e p he g hg hs) =
      Resolvent.Auxiliary.groundSourceVector e (-p) he g hg hs := by
  have h := congrArg (fun u : Hamiltonian.HighEnergySpace (-(-p)) 1 =>
      Energy.embedding (-(-p)) (u : EnergySpace (-(-p))))
    (SelfEnergy.groundSourceEnergy_reflection e p he g hg hs)
  change Energy.embedding (-(-p)) (Symmetry.energyReflection (-p)
    (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs : EnergySpace (-p))) = _ at h
  rw [Symmetry.energyReflection_intertwines] at h
  exact h

end WeakCoupling.Kernel.Regularity
