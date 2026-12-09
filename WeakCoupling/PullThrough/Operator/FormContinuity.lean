module

public import WeakCoupling.PullThrough.Operator.FormRepresentative
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of the cutoff residual form

The cutoff residual form varies continuously in operator norm. On bounded momentum sets
it has a uniform bound in the fixed energy-space norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.PullThrough.Operator

theorem cutoffCommonFormOperator_continuous (n : ℕ) (e : ℝ) (p0 : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ)
    (Λ : Analysis.PositiveCutoff) :
    Continuous (fun p : Fock.Momentum => Cutoff.Convergence.formOperator n e p0 p hn he g Λ) := by
  let I := (Hamiltonian.HighEnergySpace (-p0) n).subtypeL
  let J := Hamiltonian.highEnergyEmbedding (-p0) n
  let A := Analysis.Forms.formRepresentative (Interaction.cutoffForm g Λ.val Λ.property (-p0))
  let c : ℂ := ((e-1+(n : ℝ) : ℝ) : ℂ)
  have hf : Continuous (fun p : Fock.Momentum => fixedFreeFormOperator (-p0) (-p)+A) :=
    ((fixedFreeFormOperator_continuous (-p0)).comp continuous_neg).add continuous_const
  have hr : Continuous (fun p : Fock.Momentum =>
      I.adjoint.comp ((fixedFreeFormOperator (-p0) (-p)+A).comp I)-c • (J.adjoint.comp J)) :=
    (continuous_const.clm_comp (hf.clm_comp continuous_const)).sub continuous_const
  convert hr using 1
  funext p
  exact cutoffCommonFormOperator_fixed_representative n e p0 p hn he g Λ

theorem cutoffCommonFormOperator_bounded_on (n : ℕ) (e : ℝ) (p0 : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ)
    (Λ : Analysis.PositiveCutoff) (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ‖Cutoff.Convergence.formOperator n e p0 p hn he g Λ‖ ≤ C := by
  have hcont := cutoffCommonFormOperator_continuous n e p0 hn he g Λ
  have hEndNorm : Continuous (fun T : Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n => ‖T‖) :=
    @continuous_norm (Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n)
      (ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℂ)
        (E := Hamiltonian.HighEnergySpace (-p0) n) (F := Hamiltonian.HighEnergySpace (-p0) n)).toSeminormedAddGroup
  have hnorm : Continuous (fun p : Fock.Momentum => ‖Cutoff.Convergence.formOperator n e p0 p hn he g Λ‖) :=
    hEndNorm.comp hcont
  have hb := (hK.isCompact_closure.image hnorm).isBounded
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  refine ⟨max C 0+1,by positivity,?_⟩
  intro p hp
  have hn : ‖Cutoff.Convergence.formOperator n e p0 p hn he g Λ‖ ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Cutoff.Convergence.formOperator n e p0 p hn he g Λ).opNorm_nonneg]
      using hC _ ⟨p,subset_closure hp,rfl⟩
  exact hn.trans (by linarith [le_max_left C 0])

end WeakCoupling.PullThrough.Operator
