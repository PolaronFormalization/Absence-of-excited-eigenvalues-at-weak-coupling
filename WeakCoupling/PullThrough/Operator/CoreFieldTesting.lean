module

public import WeakCoupling.PullThrough.Operator.CoreTesting

/-!
# Testing the cutoff core field

The projected cutoff field identity is tested against complex L² scalar functions.
Creation and annihilation pairings are evaluated on the finite-sector core.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem projectedCutoffCore_field_test (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Lambda : Analysis.PositiveCutoff) (e : ℝ) (u w : Fock.Core.domain) (chi : Fock.OneParticleSpace) :
    Integrable (fun k => (starRingEnd ℂ) (chi k)*
      ⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ) volume ∧
    (∫ k, (starRingEnd ℂ) (chi k)*⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ)=
      ⟪Fock.Field.creationRestriction chi (Fock.Core.numberLift w),
        (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u : Fock.Space)⟫_ℂ -
      ∫ k, ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ := by
  obtain ⟨hfirst,hfirstEq⟩ := projectedCutoffCore_output_test g P n Lambda e u w chi
  have htail : Integrable (fun k => ((starRingEnd ℂ) (chi k)*
      Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
      ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) volume := by
    simpa only [RCLike.inner_apply'] using
      (L2.integrable_inner (𝕜 := ℂ) chi (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property)).mul_const
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ
  have he : (fun k => (starRingEnd ℂ) (chi k)*
      ⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ) =ᵐ[volume]
      (fun k => (starRingEnd ℂ) (chi k)*⟪(w : Fock.Space),
        Fock.annihilationField (Fock.Core.numberLift (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u)) k⟫_ℂ -
        ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
          ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) := by
    filter_upwards [Fock.Commutators.projectedCutoffShiftField_ae g P n Lambda e u] with k hk
    rw [hk,inner_sub_right,inner_smul_right]
    ring
  refine ⟨(hfirst.sub htail).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hfirst htail,hfirstEq]

end WeakCoupling.PullThrough.Operator
