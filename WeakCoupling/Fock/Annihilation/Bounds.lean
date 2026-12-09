module

public import WeakCoupling.Fock.AnnihilationField
public import WeakCoupling.Fock.Core.EnergyDensity
public import WeakCoupling.Energy.Number

/-!
# Energy weights after annihilation

Removing one momentum changes the total momentum from P to P-k and relates the remaining
energy weight to the original free symbol. The resulting scalar identity controls the
weighted annihilation representative by the free graph norm.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

theorem totalMomentum_insert_zero (n : ℕ) (k : Fock.Momentum) (K : Fock.Configuration n) :
    Fock.sectorMomentum (n+1) ((Fock.splitCoordinates n 0).symm (k,K)) =
      k + Fock.sectorMomentum n K := by
  unfold Fock.sectorMomentum
  rw [Fin.sum_univ_succ]
  simp only [Fock.insertCoordinate_same]
  rfl

theorem movingEnergyWeight_exact (P k : Fock.Momentum) (n : ℕ) (K : Fock.Configuration n) :
    Froehlich.Fiber.energyWeight (P-k) n K ^ 2 =
      Froehlich.Fiber.freeSymbol P (n+1) ((Fock.splitCoordinates n 0).symm (k,K)) := by
  rw [Froehlich.Fiber.energyWeight_sq]
  unfold Froehlich.Fiber.freeSymbol
  rw [totalMomentum_insert_zero]
  have he : Fock.sectorMomentum n K - (P-k) = k + Fock.sectorMomentum n K - P := by module
  rw [he]
  push_cast
  ring

theorem movingEnergyWeight_numerical (P k : Fock.Momentum) (n : ℕ) (K : Fock.Configuration n) :
    (n+1 : ℝ) * Froehlich.Fiber.energyWeight (P-k) n K ^ 2 ≤
      Froehlich.Fiber.freeSymbol P (n+1) ((Fock.splitCoordinates n 0).symm (k,K)) ^ 2 := by
  rw [movingEnergyWeight_exact]
  have hn : (n+1 : ℝ) ≤
      Froehlich.Fiber.freeSymbol P (n+1) ((Fock.splitCoordinates n 0).symm (k,K)) := by
    unfold Froehlich.Fiber.freeSymbol
    push_cast
    linarith [sq_nonneg ‖Fock.sectorMomentum (n+1)
      ((Fock.splitCoordinates n 0).symm (k,K)) - P‖]
  simpa only [pow_two] using
    mul_le_mul_of_nonneg_right hn (Froehlich.Fiber.freeSymbol_nonneg P (n+1) _)

/-- The weighted representative to be assembled in Bochner L².
Its definition does not evaluate a class at a prescribed momentum as an
operator: the representative is used only under almost-everywhere statements. -/
def movingEnergySection (P : Fock.Momentum) (n : ℕ)
    (u : Fock.AmbientSector (n+1)) (p : Fock.Momentum × Fock.Configuration n) : ℂ :=
  (Real.sqrt (n+1 : ℕ) : ℂ) * (Froehlich.Fiber.energyWeight (P-p.1) n p.2 : ℂ) *
    u ((Fock.splitCoordinates n 0).symm p)

theorem movingEnergySection_norm_sq (P : Fock.Momentum) (n : ℕ)
    (u : Fock.AmbientSector (n+1)) (p : Fock.Momentum × Fock.Configuration n) :
    ‖movingEnergySection P n u p‖ ^ 2 =
      (n+1 : ℝ) *
        Froehlich.Fiber.freeSymbol P (n+1) ((Fock.splitCoordinates n 0).symm p) *
          ‖u ((Fock.splitCoordinates n 0).symm p)‖ ^ 2 := by
  unfold movingEnergySection
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight _ _ _)),
    movingEnergyWeight_exact]
  rw [Real.sq_sqrt (Nat.cast_nonneg (n+1))]
  simp only [Nat.cast_add, Nat.cast_one, Prod.mk.eta]

end WeakCoupling.Fock.Annihilation
