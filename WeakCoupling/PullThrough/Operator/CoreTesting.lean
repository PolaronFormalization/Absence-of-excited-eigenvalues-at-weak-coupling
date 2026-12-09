module

public import WeakCoupling.Fock.Commutators.ProjectedCore
public import WeakCoupling.Fock.SmearedFields
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Scalar tests of annihilation fields

Complex scalar tests express annihilation fields through smeared creation pairings. For
core vectors, the shifted operator output is again a core vector, so these pairings are
defined.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem smearedCreation_test_integral (chi : Fock.OneParticleSpace) (w z : Fock.NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (chi k)*
      ⟪Fock.numberFormEmbedding w,Fock.annihilationField z k⟫_ℂ) volume ∧
    (∫ k, (starRingEnd ℂ) (chi k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField z k⟫_ℂ)=
      ⟪Fock.Field.creationRestriction chi w,Fock.numberFormEmbedding z⟫_ℂ := by
  let L := innerSL ℂ (Fock.numberFormEmbedding w)
  have hv := Fock.smeared_annihilation_integrable chi z
  have hi := L.integrable_comp hv
  change Integrable (fun k => ⟪Fock.numberFormEmbedding w,(starRingEnd ℂ) (chi k) • Fock.annihilationField z k⟫_ℂ) volume at hi
  have hs : Integrable (fun k => (starRingEnd ℂ) (chi k)*
      ⟪Fock.numberFormEmbedding w,Fock.annihilationField z k⟫_ℂ) volume := by
    simpa only [inner_smul_right] using hi
  refine ⟨hs,?_⟩
  calc
    _ = ∫ k, L ((starRingEnd ℂ) (chi k) • Fock.annihilationField z k) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun k => (inner_smul_right _ _ _).symm)
    _ = L (∫ k, (starRingEnd ℂ) (chi k) • Fock.annihilationField z k) := L.integral_comp_comm hv
    _ = ⟪Fock.numberFormEmbedding w,Fock.Field.annihilationRestriction chi z⟫_ℂ := by
      rw [←Fock.smeared_annihilation_integral chi z]
      rfl
    _ = _ := (Fock.smeared_adjoint_pairing chi w z).symm

theorem projectedCutoffCore_output_test (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Lambda : Analysis.PositiveCutoff) (e : ℝ) (u w : Fock.Core.domain) (chi : Fock.OneParticleSpace) :
    Integrable (fun k => (starRingEnd ℂ) (chi k)*⟪(w : Fock.Space),
      Fock.annihilationField (Fock.Core.numberLift (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u)) k⟫_ℂ) volume ∧
    (∫ k, (starRingEnd ℂ) (chi k)*⟪(w : Fock.Space),
      Fock.annihilationField (Fock.Core.numberLift (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u)) k⟫_ℂ)=
      ⟪Fock.Field.creationRestriction chi (Fock.Core.numberLift w),
        (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u : Fock.Space)⟫_ℂ := by
  simpa only [Fock.Core.numberLift_embedding] using
    smearedCreation_test_integral chi (Fock.Core.numberLift w)
      (Fock.Core.numberLift (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u))

end WeakCoupling.PullThrough.Operator
