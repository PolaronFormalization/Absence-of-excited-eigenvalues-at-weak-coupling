module

import WeakCoupling

/-!
# Main theorem interface

This example checks the public theorem against its complete mathematical
statement on the canonical signed-coupling Hamiltonian. In particular it uses
the full real spectrum, the closed momentum ball, and a nonzero vector in the
operator domain. This file is verification infrastructure, not a library import.
-/

#check @WeakCoupling.absence
#print axioms WeakCoupling.absence

example :
    ∃ gStar : ℝ, 0 < gStar ∧ ∀ (g : ℝ) (P : Fock.Momentum),
      |g| < gStar → ‖P‖ ≤ 1 / 4 →
        ((Froehlich.Signed.Fiber.hamiltonian g P).realSpectrum ∩
            Set.Iio ((Froehlich.Signed.Fiber.hamiltonian g 0).groundEnergy + 1) =
          {(Froehlich.Signed.Fiber.hamiltonian g P).groundEnergy}) ∧
        (∃ u : (Froehlich.Signed.Fiber.hamiltonian g P).domain,
          (u : Fock.Space) ≠ 0 ∧
          Froehlich.Signed.Fiber.hamiltonian g P u =
            ((Froehlich.Signed.Fiber.hamiltonian g P).groundEnergy : ℂ) •
              (u : Fock.Space)) :=
  WeakCoupling.absence
