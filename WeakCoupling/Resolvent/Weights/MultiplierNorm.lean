module

public import WeakCoupling.Fock.Core.Multipliers

/-!
# Norm bounds for Fock multipliers

Uniform pointwise bounds on sector multipliers imply the same operator-norm bound on the full Fock Hilbert sum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakCoupling.Resolvent.Weights

theorem fockOperator_norm_le_of_ae_sector_norm
    (T : Fock.Space →L[ℂ] Fock.Space) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ (u : Fock.Space) (n : ℕ), ∀ᵐ K ∂Fock.sectorMeasure n,
      ‖Energy.physicalSector n ((T u) n) K‖ ≤ C*‖Energy.physicalSector n (u n) K‖) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound T hC
  intro u
  have hsector : ∀ n, ‖(T u) n‖ ≤ C*‖u n‖ := by
    intro n
    have hs : ‖Energy.physicalSector n ((T u) n)‖ ≤ C*‖Energy.physicalSector n (u n)‖ :=
      MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul (hT u n)
    simpa only [LinearIsometry.norm_map] using hs
  have hp : ‖T u‖ ≤ ‖(C : ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖(T u) n‖ ≤ ‖(C : ℂ) • u n‖
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
    exact hsector n
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] using hp

theorem fockOperator_norm_le_of_ae_multiplier
    (T : Fock.Space →L[ℂ] Fock.Space)
    (m : ∀ n, Fock.Configuration n → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n K, ‖m n K‖ ≤ C)
    (hT : ∀ (u : Fock.Space) (n : ℕ),
      (fun K => m n K • Energy.physicalSector n (u n) K) =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n ((T u) n)) : ‖T‖ ≤ C := by
  apply fockOperator_norm_le_of_ae_sector_norm T C hC
  intro u n
  filter_upwards [hT u n] with K hK
  rw [← hK,norm_smul]
  exact mul_le_mul_of_nonneg_right (hbound n K) (norm_nonneg _)

end WeakCoupling.Resolvent.Weights
