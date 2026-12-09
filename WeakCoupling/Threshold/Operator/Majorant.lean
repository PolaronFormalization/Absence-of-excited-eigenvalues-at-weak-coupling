module

public import WeakCoupling.Threshold.Operator.Kernel
public import WeakCoupling.Analysis.IntegralOperator.Boundedness

/-!
# Majorant L2

A square-integrable majorant controls the threshold source coefficient uniformly on the
momentum ball, including zero momentum.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Threshold.Operator

theorem kernelMajorant_square (P q : Fock.Momentum) :
    (kernelMajorant P q)^2 = (Analysis.Measure.omega q)^2*Analysis.Measure.muDensity P q := by
  rw [kernelMajorant,mul_pow,Analysis.Measure.wDensity_sq]

theorem kernelMajorant_memLp (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    MemLp (kernelMajorant P) 2 volume := by
  obtain ⟨CI,hCI,hB⟩ := Analysis.Measure.omega_moments_uniform
  apply (memLp_two_iff_integrable_sq (kernelMajorant_measurable P).aestronglyMeasurable).mpr
  have heq : (fun q => (kernelMajorant P q)^2) =
      (fun q => (Analysis.Measure.omega q)^2*Analysis.Measure.muDensity P q) := funext (kernelMajorant_square P)
  rw [heq]
  exact (hB P hP).1.1

theorem kernelMajorant_squaredNorm_uniform : ∃ CI : ℝ, 0 < CI ∧
    ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖(kernelMajorant_memLp P hP).toLp (kernelMajorant P)‖^2 ≤ CI := by
  obtain ⟨CI,hCI,hB⟩ := Analysis.Measure.omega_moments_uniform
  refine ⟨CI,hCI,?_⟩
  intro P hP
  rw [MathPhys.L2.norm_sq (𝕜 := ℝ)]
  calc
    _ = ∫ q : Fock.Momentum,(Analysis.Measure.omega q)^2*Analysis.Measure.muDensity P q := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (kernelMajorant_memLp P hP)] with q hq
      rw [hq,Real.norm_eq_abs,abs_of_nonneg (kernelMajorant_nonnegative P q),kernelMajorant_square]
    _ ≤ CI := (hB P hP).1.2

/-- The source coefficient is dominated by the same L2 majorant;
no unweighted w_P or v_g vector is needed at P=0. -/
theorem sourceCoefficient_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ‖sourceCoefficient e he g hg hs P q‖ ≤ C * |g| * kernelMajorant P q := by
  obtain ⟨C,hC,hB⟩ := Kernel.Cancellation.psi_uniform_bound
  refine ⟨(5/4 : ℝ)*C,by positivity,?_⟩
  intro e he g hg hs P q hP
  have hsum : Analysis.Measure.omega q+‖P‖ ≤ (5/4 : ℝ) := by linarith [Analysis.Measure.omega_le_one q]
  have hgw : 0 ≤ |g| * Analysis.Measure.wDensity P q := mul_nonneg (abs_nonneg g) (Analysis.Measure.wDensity_nonneg P q)
  simp only [sourceCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Analysis.Measure.wDensity_nonneg P q)]
  calc
    _ ≤ |g| * Analysis.Measure.wDensity P q*(C*Analysis.Measure.omega q*(Analysis.Measure.omega q+‖P‖)) :=
      mul_le_mul_of_nonneg_left (hB e he g hg hs P q hP) hgw
    _ ≤ |g| * Analysis.Measure.wDensity P q*(C*Analysis.Measure.omega q*(5/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
        (mul_nonneg hC.le (Analysis.Measure.omega_nonneg q))) hgw
    _ = _ := by unfold kernelMajorant; ring

end WeakCoupling.Threshold.Operator
