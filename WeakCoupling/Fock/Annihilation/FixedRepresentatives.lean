module

public import WeakCoupling.Fock.Annihilation.Cutoff

/-!
# Representatives after fixing the energy norm

The restricted product-space construction has the explicit energy-weighted annihilation
representative. Taking sections identifies this representative almost everywhere with
the original annihilation field on the chosen momentum set.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Classical
namespace WeakCoupling.Fock.Annihilation

theorem fixedProductClass_physical (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (x : Energy.GraphSpace P) (n : ℕ) :
    fixedProductClass P K hK R hR hKR x n
      =ᵐ[(volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)]
        (fun p => if p.1 ∈ K then
          (Froehlich.Fiber.energyWeight 0 n p.2 : ℂ) * (Real.sqrt (n+1 : ℕ) : ℂ) *
            Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1))
              ((Fock.splitCoordinates n 0).symm p) else 0) := by
  classical
  filter_upwards [MathPhys.L2.boundedMultiplier_ae (fixedEnergyRatio P K n)
    (fixedEnergyRatio_measurable P K hK n)
    (Eventually.of_forall (fixedEnergyRatio_bound P K R hR hKR n)) (movingProductClass P x n),
    movingProductClass_ae P x n] with p hp hm
  have he : fixedProductClass P K hK R hR hKR x n p =
      fixedEnergyRatio P K n p • movingProductClass P x n p := hp.symm
  rw [he, hm]
  simp only [smul_eq_mul]
  by_cases hk : p.1 ∈ K
  · have hp' : p ∈ K ×ˢ (Set.univ : Set (Fock.Configuration n)) := ⟨hk,Set.mem_univ _⟩
    simp only [fixedEnergyRatio, Set.indicator_of_mem hp', ite_eq_left hk, movingEnergySection,
      Complex.ofReal_div]
    have hn : (Froehlich.Fiber.energyWeight (P-p.1) n p.2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight _ _ _)))
    field_simp [hn]
  · have hp' : p ∉ K ×ˢ (Set.univ : Set (Fock.Configuration n)) := fun h => hk h.1
    simp only [fixedEnergyRatio, Set.indicator_of_notMem hp', zero_mul, ite_eq_right hk]

theorem fixedAmbientSectorField_physical (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      (fun L => (Froehlich.Fiber.energyWeight 0 n L : ℂ) * Energy.physicalSector n
        ((K.indicator (Fock.annihilationField (numberCoordinates P x)) k) n) L)
        =ᵐ[Fock.sectorMeasure n] fixedAmbientSectorField P K hK R hR hKR x n k := by
  classical
  have hs (n : ℕ) := Fock.Currying.productUnitary_sections volume (Fock.sectorMeasure n)
    (fixedAmbientSectorField P K hK R hR hKR x n)
  have hc (n : ℕ) := Measure.ae_ae_of_ae_prod (fixedProductClass_physical P K hK R hR hKR x n)
  have ha := Fock.annihilationField_representative_common_ae (numberCoordinates P x)
  rw [numberCoordinates_embedding] at ha
  filter_upwards [ae_all_iff.mpr hs, ae_all_iff.mpr hc, ha] with k hs hc ha
  intro n
  have he : Analysis.L2.productUnitary volume (Fock.sectorMeasure n)
      (fixedAmbientSectorField P K hK R hR hKR x n) =
      fixedProductClass P K hK R hR hKR x n :=
    (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).apply_symm_apply _
  have hn := hs n
  rw [he] at hn
  have han := ha n
  rw [Fock.Core.kernelRepresentative_physical] at han
  filter_upwards [hn, hc n, han,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)] with L hL hcL haL hzero
  by_cases hk : k ∈ K
  · rw [Set.indicator_of_mem hk]
    rw [← hL, hcL, ite_eq_left hk, haL]
    simp only [smul_eq_mul]
    dsimp only [Energy.physicalSector]
    ring
  · rw [Set.indicator_of_notMem hk]
    change (Froehlich.Fiber.energyWeight 0 n L : ℂ) * Energy.physicalSector n (0 : Fock.Sector n) L = _
    rw [map_zero]
    simp only [Pi.zero_apply] at hzero
    rw [hzero, mul_zero]
    have hc0 := hcL
    simp only [ite_eq_right hk] at hc0
    exact hc0.symm.trans hL

end WeakCoupling.Fock.Annihilation
