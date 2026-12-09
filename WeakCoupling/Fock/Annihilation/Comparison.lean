module

public import WeakCoupling.Fock.Annihilation.EnergyDomain

/-!
# From moving energy to a fixed energy norm

The moving-energy annihilation field satisfies an integral bound controlled by the free
graph norm. On a bounded set of the removed momentum, comparison of the energy weights
gives a bound in one fixed energy space.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

theorem movingField_sharp_bound (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ‖movingField P x‖ ^ 2 ≤ ‖Energy.freeActionOnGraph P x‖ ^ 2 := by
  rw [movingField, LinearIsometryEquiv.norm_map, Analysis.lp_norm_sq,
    Fock.norm_sq_eq_tsum]
  have hs := (Analysis.memℓp_two_iff_sq _).mp (Energy.freeActionOnGraph P x).property
  have hsucc : (∑' n : ℕ, ‖Energy.freeActionOnGraph P x (n+1)‖ ^ 2) ≤
      ∑' n : ℕ, ‖Energy.freeActionOnGraph P x n‖ ^ 2 := by
    rw [hs.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  apply le_trans _ hsucc
  apply Summable.tsum_le_tsum
  · intro n
    change ‖movingSectorField P x n‖ ^ 2 ≤ _
    rw [movingSectorField_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (movingAmbientSectorField_norm_le P x n)
  · exact (Analysis.memℓp_two_iff_sq _).mp (movingSectorSum P x).property
  · exact (summable_nat_add_iff 1).mpr hs

theorem energySlice_exact_integral (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    (∫ k : Fock.Momentum, ‖energySlice P x k‖ ^ 2) =
      ∑' n : ℕ, ∫ K : Fock.Configuration (n+1), (n+1 : ℝ) * Froehlich.Fiber.freeSymbol P (n+1) K *
        ‖Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1)) K‖ ^ 2 := by
  have he : (fun k : Fock.Momentum => ‖energySlice P x k‖ ^ 2) =
      (fun k => ‖movingField P x k‖ ^ 2) := by
    funext k
    exact congrArg (fun r : ℝ => r^2) ((Froehlich.Fiber.energyCoordinates (P-k)).symm.norm_map _)
  rw [he, ← MathPhys.L2.norm_sq (𝕜 := ℂ), movingField_norm_sq,
    movingAmbientField_norm_sq]

theorem energySlice_integral_bound (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    (∫ k : Fock.Momentum, ‖energySlice P x k‖ ^ 2) ≤ ‖Energy.freeActionOnGraph P x‖ ^ 2 := by
  have he : (fun k : Fock.Momentum => ‖energySlice P x k‖ ^ 2) =
      (fun k => ‖movingField P x k‖ ^ 2) := by
    funext k
    exact congrArg (fun r : ℝ => r^2) ((Froehlich.Fiber.energyCoordinates (P-k)).symm.norm_map _)
  rw [he, ← MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact movingField_sharp_bound P x

def fixedFieldConstant (P : Fock.Momentum) (R : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + (‖P‖ + R)^2))

theorem fixedEnergyWeight_bound (P k : Fock.Momentum) (R : ℝ) (hR : 0 ≤ R) (hk : ‖k‖ ≤ R)
    (n : ℕ) (K : Fock.Configuration n) :
    Froehlich.Fiber.energyWeight 0 n K ≤ fixedFieldConstant P R * Froehlich.Fiber.energyWeight (P-k) n K := by
  dsimp only [fixedFieldConstant]
  apply (sq_le_sq₀ (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight 0 n K))
    (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight _ _ _)))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have ht : ‖0-(P-k)‖ ≤ ‖P‖ + R := by
    simpa only [zero_sub, norm_neg] using (norm_sub_le P k).trans (add_le_add (le_refl ‖P‖) hk)
  have hs := (sq_le_sq₀ (norm_nonneg (0-(P-k))) (by positivity : 0 ≤ ‖P‖+R)).mpr ht
  exact (Energy.weight_change_sq 0 (P-k) n K).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end WeakCoupling.Fock.Annihilation
