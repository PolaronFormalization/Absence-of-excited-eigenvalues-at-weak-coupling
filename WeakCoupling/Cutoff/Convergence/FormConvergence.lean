module

public import WeakCoupling.Cutoff.Convergence.FormRepresentatives

/-!
# Uniform convergence of the common-space form operators

The ultraviolet interaction estimate controls the norm of the difference between the
cutoff and singular form representatives. The estimate gives uniform convergence on
bounded sets of the total momentum.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Cutoff.Convergence

private theorem operatorNorm_le_of_inner_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ w u, ‖⟪w,D u⟫_ℂ‖ ≤ C*‖w‖*‖u‖) : ‖D‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hp := h (D u) u
  rw [inner_self_eq_norm_sq_to_K] at hp
  change ‖((‖D u‖ : ℂ)^2)‖ ≤ C*‖D u‖*‖u‖ at hp
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hp
  by_cases hz : D u=0
  · simp only [hz,norm_zero]
    exact mul_nonneg hC (norm_nonneg u)
  · have hn := norm_pos_iff.mpr hz
    nlinarith

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ)

theorem formOperator_norm_error (Λ : Analysis.PositiveCutoff) (hΛ : 1 ≤ Λ.val) :
    ‖formOperator n e p0 p hn he g Λ-singularFormOperator n e p0 p hn he g‖ ≤
      Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val := by
  apply operatorNorm_le_of_inner_bound _ _
    (div_nonneg (mul_nonneg Interaction.LiebYamazaki.tailConstant_pos.le (abs_nonneg g)) (Real.sqrt_nonneg _))
  intro w u
  rw [formOperator_difference_inner n e p0 p hn he g Λ]
  have hb := Interaction.singular_cutoff_error g Λ.val hΛ (-p0) (w : EnergySpace (-p0)) (u : EnergySpace (-p0))
  have hr : ‖Interaction.cutoffForm g Λ.val Λ.property (-p0) w u-Interaction.form g (-p0) w u‖ =
      ‖(Interaction.form g (-p0)-Interaction.cutoffForm g Λ.val Λ.property (-p0)) w u‖ := by
    change ‖Interaction.cutoffForm g Λ.val Λ.property (-p0) w u-Interaction.form g (-p0) w u‖ =
      ‖Interaction.form g (-p0) w u-Interaction.cutoffForm g Λ.val Λ.property (-p0) w u‖
    exact norm_sub_rev _ _
  rw [hr]
  exact hb

include hn in
theorem formOperator_uniform_on (K : Set Fock.Momentum) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => formOperator n e p0 p hn he g Λ)
      (fun p : Fock.Momentum => singularFormOperator n e p0 p hn he g) atTop K := by
  let : PseudoMetricSpace (Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n) :=
    ContinuousLinearMap.toPseudoMetricSpace
  have ht := (Interaction.cutoffTailError_tendsto g).comp Interaction.positiveCutoff_coe_tendsto
  change Tendsto (fun Λ : Analysis.PositiveCutoff => Interaction.cutoffTailError g Λ.val) atTop (𝓝 (0 : ℝ)) at ht
  have hlarge : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, 1 ≤ Λ.val :=
    Interaction.positiveCutoff_coe_tendsto.eventually (eventually_ge_atTop 1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have hrate := (tendsto_order.1 ht).2 eps heps
  filter_upwards [hlarge,hrate] with Λ hΛ hrateΛ
  intro p _
  change ‖-singularFormOperator n e p0 p hn he g+
    formOperator n e p0 p hn he g Λ‖ < eps
  rw [add_comm,←sub_eq_add_neg]
  exact (formOperator_norm_error n e p0 p hn he g Λ hΛ).trans_lt hrateΛ

end WeakCoupling.Cutoff.Convergence
