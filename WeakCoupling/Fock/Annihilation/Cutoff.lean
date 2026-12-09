module

public import WeakCoupling.Fock.Annihilation.Comparison

/-!
# Restricting annihilation to a bounded momentum set

A measurable bounded ratio converts the moving energy weight to the fixed weight at
zero, with an indicator restricting the external momentum. Multiplication by this ratio
gives bounded product-space representatives and their sectorwise norm estimates.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

def fixedEnergyRatio (P : Fock.Momentum) (K : Set Fock.Momentum) (n : ℕ)
    (p : Fock.Momentum × Fock.Configuration n) : ℂ :=
  (K ×ˢ Set.univ).indicator (fun p =>
    ((Froehlich.Fiber.energyWeight 0 n p.2 / Froehlich.Fiber.energyWeight (P-p.1) n p.2 : ℝ) : ℂ)) p

theorem fixedEnergyRatio_measurable (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K) (n : ℕ) :
    Measurable (fixedEnergyRatio P K n) :=
  (Complex.continuous_ofReal.measurable.comp
    (((Froehlich.Fiber.energyWeight_measurable 0 n).comp measurable_snd).div (movingEnergyWeight_measurable P n))).indicator
      (hK.prod MeasurableSet.univ)

theorem fixedEnergyRatio_bound (P : Fock.Momentum) (K : Set Fock.Momentum) (R : ℝ) (hR : 0 ≤ R)
    (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (n : ℕ) (p : Fock.Momentum × Fock.Configuration n) :
    ‖fixedEnergyRatio P K n p‖ ≤ fixedFieldConstant P R := by
  classical
  by_cases hp : p.1 ∈ K
  · have hpos := zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (P-p.1) n p.2)
    have hp' : p ∈ K ×ˢ (Set.univ : Set (Fock.Configuration n)) := ⟨hp, Set.mem_univ _⟩
    simp only [fixedEnergyRatio, Set.indicator_of_mem hp',
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight 0 n p.2)) hpos.le)]
    exact (div_le_iff₀ hpos).mpr (fixedEnergyWeight_bound P p.1 R hR (hKR p.1 hp) n p.2)
  · have hp' : p ∉ K ×ˢ (Set.univ : Set (Fock.Configuration n)) := fun h => hp h.1
    simp only [fixedEnergyRatio, Set.indicator_of_notMem hp',
      norm_zero]
    exact Real.sqrt_nonneg _

def fixedProductClass (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (x : Energy.GraphSpace P) (n : ℕ) :
    Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
  MathPhys.L2.boundedMultiplier (fixedEnergyRatio P K n) (fixedEnergyRatio_measurable P K hK n)
    (Eventually.of_forall (fixedEnergyRatio_bound P K R hR hKR n)) (movingProductClass P x n)

theorem fixedProductClass_norm (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (x : Energy.GraphSpace P) (n : ℕ) :
    ‖fixedProductClass P K hK R hR hKR x n‖ ≤
      fixedFieldConstant P R * ‖movingProductClass P x n‖ := by
  let A : Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) →L[ℂ]
      Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
    MathPhys.L2.boundedMultiplier (fixedEnergyRatio P K n) (fixedEnergyRatio_measurable P K hK n)
      (Eventually.of_forall (fixedEnergyRatio_bound P K R hR hKR n))
  have hA : ‖A‖ ≤ fixedFieldConstant P R :=
    MathPhys.L2.boundedMultiplier_opNorm_le (fixedEnergyRatio P K n)
      (fixedEnergyRatio_measurable P K hK n) (Real.sqrt_nonneg _)
      (Eventually.of_forall (fixedEnergyRatio_bound P K R hR hKR n))
  exact (A.le_opNorm (movingProductClass P x n)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

def fixedAmbientSectorField (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (x : Energy.GraphSpace P) (n : ℕ) : Lp (Fock.AmbientSector n) 2 (volume : Measure Fock.Momentum) :=
  (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).symm
    (fixedProductClass P K hK R hR hKR x n)

end WeakCoupling.Fock.Annihilation
