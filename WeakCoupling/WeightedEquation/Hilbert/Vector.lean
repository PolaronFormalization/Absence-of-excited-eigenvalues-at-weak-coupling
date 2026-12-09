module

public import WeakCoupling.Threshold.Operator.Integral

/-!
# Weighted Vector

The weighted solution determines a square-integrable physical vector; its vanishing
estimate also handles zero total momentum.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Hilbert

/-- The physical coefficient; its weighted vanishing controls P=0. -/
def coefficient (g : ℝ) (P : Fock.Momentum) (eta : Fock.Momentum → ℝ)
    (q : Fock.Momentum) : ℂ := (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(eta q : ℂ)

theorem coefficient_memLp (g : ℝ) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (eta : Fock.Momentum → ℝ) (hEta : AEStronglyMeasurable eta volume) (M : ℝ)
    (hBound : ∀ᵐ q ∂volume, |eta q| ≤ M*Analysis.Measure.omega q) :
    MemLp (coefficient g P eta) 2 volume := by
  have hw : AEStronglyMeasurable (fun q : Fock.Momentum => (Analysis.Measure.wDensity P q : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (Analysis.Measure.wDensity_measurable P)).aestronglyMeasurable
  have he : AEStronglyMeasurable (fun q : Fock.Momentum => (eta q : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hEta
  have hm : AEStronglyMeasurable (coefficient g P eta) volume := by
    simpa only [coefficient,Pi.mul_def] using! (hw.const_mul (g : ℂ)).mul he
  apply ((Threshold.Operator.kernelMajorant_memLp P hP).const_mul (|g| * M)).mono' hm
  filter_upwards [hBound] with q hq
  simp only [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Analysis.Measure.wDensity_nonneg P q)]
  calc
    _ ≤ |g| * Analysis.Measure.wDensity P q*(M*Analysis.Measure.omega q) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg g) (Analysis.Measure.wDensity_nonneg P q))
    _ = _ := by rw [Threshold.Operator.kernelMajorant]; ring

/-- Complex L2 vector, never an unweighted singular source. -/
def vector (g : ℝ) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (eta : Fock.Momentum → ℝ) (hEta : AEStronglyMeasurable eta volume) (M : ℝ)
    (hBound : ∀ᵐ q ∂volume, |eta q| ≤ M*Analysis.Measure.omega q) : Fock.OneParticleSpace :=
  (coefficient_memLp g P hP eta hEta M hBound).toLp
    (coefficient g P eta)

theorem vector_ae (g : ℝ) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (eta : Fock.Momentum → ℝ) (hEta : AEStronglyMeasurable eta volume) (M : ℝ)
    (hBound : ∀ᵐ q ∂volume, |eta q| ≤ M*Analysis.Measure.omega q) :
    vector g P hP eta hEta M hBound =ᵐ[volume]
      coefficient g P eta := MemLp.coeFn_toLp _

end WeakCoupling.WeightedEquation.Hilbert
