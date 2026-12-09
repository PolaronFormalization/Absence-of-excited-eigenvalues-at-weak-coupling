module

public import WeakCoupling.Interaction.LiebYamazaki.VectorCoefficient
public import WeakCoupling.Fock.Commutators.Annihilation

/-!
# High Form Factors

The exact high-cutoff form factor is the sum of its three momentum components. The real
coupling keeps its sign throughout.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

theorem vectorL2_support_nat (g L Λ : ℝ) (hL : 0 < L) (S : ℕ)
    (hS : max 1 Λ ≤ (S : ℝ)) (j : Fin 3) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → vectorL2 g L Λ hL j k = 0 := by
  filter_upwards [vectorL2_bounded_support g L Λ hL j] with k hk
  intro hout
  have hΛS : Λ ≤ (S : ℝ) := (le_max_right 1 Λ).trans hS
  exact hk (hΛS.trans_lt hout)

theorem vector_momentum_sum (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ) (k : Fock.Momentum) :
    (∑ j : Fin 3, (k j : ℂ) * vectorFunction g L Λ j k) =
      (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ) - (Froehlich.Signed.cutoffFormFactor g L k : ℂ) := by
  by_cases hlo : ‖k‖ ≤ L
  · have hhi : ‖k‖ ≤ Λ := hlo.trans hLΛ
    simp only [vectorFunction, show ¬(L < ‖k‖ ∧ ‖k‖ ≤ Λ) from fun h => (not_lt.mpr hlo) h.1,
      ite_false,mul_zero,Finset.sum_const_zero,Froehlich.Signed.cutoffFormFactor,ite_eq_left hlo,ite_eq_left hhi,sub_self]
  · by_cases hhi : ‖k‖ ≤ Λ
    · have hin : L < ‖k‖ ∧ ‖k‖ ≤ Λ := ⟨lt_of_not_ge hlo,hhi⟩
      have hnorm : ‖k‖ ≠ 0 := ne_of_gt (hL.trans hin.1)
      have halgebra : (∑ j : Fin 3, k j * (g * k j / ‖k‖^3)) = g / ‖k‖ := by
        calc
          _ = (g / ‖k‖^3) * ∑ j : Fin 3, (k j)^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = (g / ‖k‖^3) * ‖k‖^2 := by rw [← EuclideanSpace.real_norm_sq_eq]
          _ = _ := by field_simp [hnorm]
      simp only [vectorFunction,ite_eq_left hin,Froehlich.Signed.cutoffFormFactor,ite_eq_left hhi,ite_eq_right hlo,
        Complex.ofReal_zero,sub_zero,Froehlich.Signed.formFactor,← Complex.ofReal_mul,← Complex.ofReal_sum]
      exact congrArg (fun x : ℝ => (x : ℂ)) halgebra
    · have hin : ¬(L < ‖k‖ ∧ ‖k‖ ≤ Λ) := fun h => hhi h.2
      simp only [vectorFunction,ite_eq_right hin,mul_zero,Finset.sum_const_zero,
        Froehlich.Signed.cutoffFormFactor,ite_eq_right hhi,ite_eq_right hlo,Complex.ofReal_zero,sub_self]

theorem vector_momentumSmearing_sum (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (S : ℕ) (hS : max 1 Λ ≤ (S : ℝ)) :
    (∑ j : Fin 3, Fock.Commutators.momentumSmearing j S (vectorL2 g L Λ hL j)) =
      Interaction.cutoffFormFactorL2 g Λ (hL.trans_le hLΛ) - Interaction.cutoffFormFactorL2 g L hL := by
  apply Lp.ext
  have hsum := Fock.finite_lp_sum_ae (volume : Measure Fock.Momentum) Finset.univ
    (fun j : Fin 3 => Fock.Commutators.momentumSmearing j S (vectorL2 g L Λ hL j))
  have hsmear (j : Fin 3) := Fock.Commutators.momentumSmearing_ae j S (vectorL2 g L Λ hL j)
    (vectorL2_support_nat g L Λ hL S hS j)
  filter_upwards [hsum,ae_all_iff.mpr hsmear,ae_all_iff.mpr (vectorL2_ae g L Λ hL),
    Lp.coeFn_sub (Interaction.cutoffFormFactorL2 g Λ (hL.trans_le hLΛ)) (Interaction.cutoffFormFactorL2 g L hL),
    Interaction.cutoffFormFactorL2_ae g Λ (hL.trans_le hLΛ),Interaction.cutoffFormFactorL2_ae g L hL]
    with k hsum hsmear hvec hsub hΛ hLo
  simp only [Pi.sub_apply] at hsub
  rw [hsum,hsub,hΛ,hLo]
  calc
    _ = ∑ j : Fin 3, (k j : ℂ) * vectorFunction g L Λ j k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hsmear j,hvec j]
    _ = _ := vector_momentum_sum g L Λ hL hLΛ k

end WeakCoupling.Interaction.LiebYamazaki