module

public import WeakCoupling.Interaction.FormFactor
public import WeakCoupling.Interaction.VacuumColumn

/-!
# Removing the cutoff in the coefficient

The cutoff form factor is bounded by the singular coefficient and eventually agrees with it at every fixed momentum. These pointwise facts provide the coefficient convergence used in dominated-convergence arguments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Kernel.Construction

theorem cutoffCoefficient_norm_le (g : ℝ) (Lambda : Analysis.PositiveCutoff) (k : Fock.Momentum) :
    ‖(Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ)‖ ≤ ‖(Froehlich.Signed.formFactor g k : ℂ)‖ := by
  by_cases hk : ‖k‖ ≤ Lambda.val
  · simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_left hk,le_refl]
  · simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_right hk,Complex.ofReal_zero,norm_zero]
    exact norm_nonneg _

theorem cutoffCoefficient_eventually_eq (g : ℝ) (k : Fock.Momentum) :
    ∀ᶠ Lambda : Analysis.PositiveCutoff in atTop,
      (Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ) = (Froehlich.Signed.formFactor g k : ℂ) := by
  have h := Interaction.positiveCutoff_coe_tendsto.eventually (eventually_ge_atTop ‖k‖)
  filter_upwards [h] with Lambda hLambda
  simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_left hLambda]

theorem cutoffCoefficient_tendsto (g : ℝ) (k : Fock.Momentum) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff => (Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ))
      atTop (𝓝 (Froehlich.Signed.formFactor g k : ℂ)) := by
  have heq : (fun Lambda : Analysis.PositiveCutoff => (Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ))
      =ᶠ[atTop] (fun _ => (Froehlich.Signed.formFactor g k : ℂ)) := cutoffCoefficient_eventually_eq g k
  exact tendsto_const_nhds.congr' heq.symm

end WeakCoupling.Kernel.Construction
