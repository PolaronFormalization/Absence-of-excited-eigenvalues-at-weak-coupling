module

public import WeakCoupling.PullThrough.Operator.CoreScalarTests

/-!
# Local scalar tests of the core identity

The core field identity is tested against arbitrary complex local L² functions.
Extending those tests by zero relates the restricted pairings to smeared creation on the
full one-particle space.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem projectedCutoffCore_local_test (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Lambda : Analysis.PositiveCutoff) (e : ℝ) (u w : Fock.Core.domain)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    Integrable (fun k => (starRingEnd ℂ) (chi k)*
      ⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ) ((volume : Measure Fock.Momentum).restrict K) ∧
    Integrable (fun k => ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
      ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) ((volume : Measure Fock.Momentum).restrict K) ∧
    (∫ k in K, (starRingEnd ℂ) (chi k)*⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ)=
      ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) (Fock.Core.numberLift w),
        (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u : Fock.Space)⟫_ℂ -
      ∫ k in K, ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ := by
  let chiG := localScalarTestExtension K hK chi
  have hchi : chiG =ᵐ[(volume : Measure Fock.Momentum).restrict K] chi :=
    localScalarTestExtension_restrict_ae K hK chi
  obtain ⟨hg,hgEq⟩ := projectedCutoffCore_field_test g P n Lambda e u w chiG
  have he : (fun k => (starRingEnd ℂ) (chiG k)*
      ⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ) =ᵐ[(volume : Measure Fock.Momentum).restrict K]
      (fun k => (starRingEnd ℂ) (chi k)*⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ) := by
    filter_upwards [hchi] with k hk
    rw [hk]
  have htailG : Integrable (fun k => ((starRingEnd ℂ) (chiG k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
      ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) volume := by
    simpa only [RCLike.inner_apply'] using
      (L2.integrable_inner (𝕜 := ℂ) chiG (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property)).mul_const
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ
  have htailAE : (fun k => ((starRingEnd ℂ) (chiG k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
      ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) =ᵐ[(volume : Measure Fock.Momentum).restrict K]
      (fun k => ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) := by
    filter_upwards [hchi] with k hk
    rw [hk]
  have htailEq : (∫ k, ((starRingEnd ℂ) (chiG k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
      ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ)=
      ∫ k in K, ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ := by
    calc
      _ = ∫ k, (starRingEnd ℂ) (chiG k)*(Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k*
          ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) := by simp only [mul_assoc]
      _ = ∫ k in K, (starRingEnd ℂ) (chiG k)*(Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k*
          ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ) :=
        (localScalarTestExtension_integral_restrict K hK chi _).symm
      _ = _ := by
        simp only [←mul_assoc]
        exact integral_congr_ae htailAE
  refine ⟨hg.restrict.congr he,htailG.restrict.congr htailAE,?_⟩
  calc
    _ = ∫ k in K, (starRingEnd ℂ) (chiG k)*
        ⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ := integral_congr_ae he.symm
    _ = ∫ k, (starRingEnd ℂ) (chiG k)*
        ⟪(w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g P n Lambda e u k⟫_ℂ :=
      localScalarTestExtension_integral_restrict K hK chi _
    _ = _ := hgEq
    _ = _ := by rw [htailEq]

end WeakCoupling.PullThrough.Operator
