module

public import WeakCoupling.Cutoff.Inverse.CommonEnergy
public import WeakCoupling.Interaction.VacuumColumn
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Uniform ultraviolet convergence of the inverses

The common-energy inverse error tends to zero uniformly on bounded momentum balls. The
convergence extends to arbitrary bounded momentum sets.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem referenceInverse_uniform_on_ball (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => referenceInverse n e p0 p hn he g hg hsmall Λ)
      (fun p : Fock.Momentum => singularReferenceInverse n e p0 p hn he g hg hsmall)
      atTop {p : Fock.Momentum | ‖p0-p‖ ≤ R} := by
  let : PseudoMetricSpace (Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n) :=
    ContinuousLinearMap.toPseudoMetricSpace
  have hr : Tendsto (fun Λ : Analysis.PositiveCutoff => (72*(1+R^2))*Interaction.cutoffTailError g Λ.val)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, mul_zero] using ((Interaction.cutoffTailError_tendsto g).comp Interaction.positiveCutoff_coe_tendsto).const_mul (72*(1+R^2))
  have hone : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, 1 ≤ Λ.val := by
    refine eventually_atTop.mpr ⟨⟨1,by norm_num⟩,?_⟩
    intro Λ hΛ
    exact hΛ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have hrate := (tendsto_order.1 hr).2 eps heps
  filter_upwards [hone,hrate] with Λ hΛ hsmallrate
  intro p hp
  change ‖-singularReferenceInverse n e p0 p hn he g hg hsmall +
    referenceInverse n e p0 p hn he g hg hsmall Λ‖ < eps
  rw [add_comm, ← sub_eq_add_neg]
  have hb := referenceInverse_error n e p0 p hn he g hg hsmall Λ hΛ R hR hp
  have hbound : ‖referenceInverse n e p0 p hn he g hg hsmall Λ -
      singularReferenceInverse n e p0 p hn he g hg hsmall‖ ≤ (72*(1+R^2))*Interaction.cutoffTailError g Λ.val := by
    calc
      _ ≤ 72*(1+R^2)*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ.val := hb
      _ = _ := by unfold Interaction.cutoffTailError; ring
  exact hbound.trans_lt hsmallrate

theorem referenceInverse_uniform_on_bounded (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => referenceInverse n e p0 p hn he g hg hsmall Λ)
      (fun p : Fock.Momentum => singularReferenceInverse n e p0 p hn he g hg hsmall)
      atTop K := by
  obtain ⟨R,hR,hsub⟩ := hK.subset_closedBall_lt 0 p0
  apply (referenceInverse_uniform_on_ball n e p0 hn he g hg hsmall R hR.le).mono
  intro p hp
  have hd : ‖p-p0‖ ≤ R := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hsub hp
  change ‖p0-p‖ ≤ R
  simpa only [norm_sub_rev] using hd

end WeakCoupling.Cutoff.Inverse
