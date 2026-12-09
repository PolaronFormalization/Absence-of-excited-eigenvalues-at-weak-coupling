module

public import WeakCoupling.Spectrum.Interacting
public import WeakCoupling.Spectrum.Free.Basic

/-!
# Absence of excited states at weak coupling

For sufficiently small signed coupling and momenta of norm at most one quarter,
the entire real spectrum below E(0)+1 consists of the ground energy. This energy
has a nonzero eigenvector in the Hamiltonian's operator domain.
-/

@[expose] public section

set_option autoImplicit false

open Froehlich.Signed.Fiber

namespace WeakCoupling

/-- The subthreshold spectrum is exactly the ground-state eigenvalue. -/
theorem absence :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g : ℝ) (P : _root_.Fock.Momentum),
      |g| < g₀ → ‖P‖ ≤ 1 / 4 →
        ((hamiltonian g P).realSpectrum ∩
          Set.Iio ((hamiltonian g 0).groundEnergy + 1) =
          {(hamiltonian g P).groundEnergy}) ∧
        (hamiltonian g P).HasEigenvalue (hamiltonian g P).groundEnergy := by
  obtain ⟨s, hs, hNonzero⟩ := Spectrum.absence_nonzero
  refine ⟨s, hs, ?_⟩
  intro g P hgs hP
  by_cases hg0 : g = 0
  · subst g
    exact Spectrum.Free.absence P hP
  · exact hNonzero g P hg0 hgs hP

end WeakCoupling
