module

public import WeakCoupling.Resolvent.Regularity.NormalizedSource

/-!
# Transporting the source functional

Changing the fiber momentum coordinates preserves the singular source functional. The equality holds as an identity of continuous energy-space functionals.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

theorem fiberSourceLoad_coordinateChange (g : ℝ) (P Q : Fock.Momentum) (u : EnergySpace Q) :
    Energy.sourceLoad g P (Energy.coordinateChange P Q u) = Energy.sourceLoad g Q u := by
  rw [Energy.sourceLoad_integral,Energy.sourceLoad_integral,Energy.coordinateChange_intertwines]

theorem fiberSourceLoad_comp_coordinateChange (g : ℝ) (P Q : Fock.Momentum) :
    (Energy.sourceLoad g P).comp (Energy.coordinateChange P Q) = Energy.sourceLoad g Q := by
  apply ContinuousLinearMap.ext
  intro u
  exact fiberSourceLoad_coordinateChange g P Q u

end WeakCoupling.Resolvent.Regularity
