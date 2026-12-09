module

public import WeakCoupling.Energy.Basic
public import Froehlich.Fiber.Energy

/-!
# Identification of the energy embedding

The sectorwise energy embedding used in the estimates agrees with the embedding in the
Fröhlich library. This identity connects the weighted-sector calculations to the
library's form and Hamiltonian constructions.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace WeakCoupling.Energy

theorem physicalSector_eq (n : ℕ) : physicalSector n = _root_.Fock.sectorEmbedding n := by
  cases n <;> rfl

/-- The inclusion used in the paper is the library's physical energy embedding. -/
theorem embedding_eq (P : _root_.Fock.Momentum) :
    embedding P = Froehlich.Fiber.energyEmbedding P := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  apply (_root_.Fock.sectorEmbedding n).injective
  apply Lp.ext
  have hp := embedding_weighted_ae P u n
  rw [physicalSector_eq] at hp
  have hq := Froehlich.Fiber.sectorEnergyEmbedding_weighted_ae P n
    (Froehlich.Fiber.energyCoordinates P u n)
  filter_upwards [hp, hq] with k hp hq
  change (Froehlich.Fiber.energyWeight P n k : ℂ) *
    _root_.Fock.sectorEmbedding n (Froehlich.Fiber.energyEmbedding P u n) k =
      _root_.Fock.sectorEmbedding n (Froehlich.Fiber.energyCoordinates P u n) k at hq
  have hn : (Froehlich.Fiber.energyWeight P n k : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt
      (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n k))
  exact mul_left_cancel₀ hn (hp.trans hq.symm)

end WeakCoupling.Energy
