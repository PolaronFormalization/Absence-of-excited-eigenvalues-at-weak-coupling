module

public import WeakCoupling.Fock.FieldPairing

/-!
# Smearing momentum-dependent fields

Pairing against the annihilation field reproduces the smeared creation and annihilation
operators. For a varying test field, the associated creation functional is integrable
and satisfies a uniform norm estimate.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock

theorem smeared_operator_integral (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k) • annihilationField u k) volume ∧
    Field.annihilationRestriction f u = ∫ k, (starRingEnd ℂ) (f k) • annihilationField u k :=
  ⟨smeared_annihilation_integrable f u, smeared_annihilation_integral f u⟩

theorem smeared_operator_annihilation_bound (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    ‖Field.annihilationRestriction f u‖ ≤ ‖f‖ *
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput u)‖ :=
  Field.annihilationRestriction_sharp_bound f u

theorem smeared_operator_creation_bound (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    ‖Field.creationRestriction f u‖ ≤ ‖f‖ *
      ‖Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
        (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity) (numberFormRootInput u))‖ :=
  Field.creationRestriction_sharp_bound f u

def varyingCreationLoad (G : Lp Fock.Space 2 (volume : Measure Fock.Momentum)) :
    Analysis.Forms.ConjugateLoad NumberFormSpace := (innerSLFlip ℂ G).comp annihilationField

theorem varyingCreationLoad_integrable
    (G : Lp Fock.Space 2 (volume : Measure Fock.Momentum)) (w : NumberFormSpace) :
    Integrable (fun k => ⟪annihilationField w k,G k⟫_ℂ) volume :=
  L2.integrable_inner (𝕜 := ℂ) (annihilationField w) G

theorem varyingCreationLoad_integral
    (G : Lp Fock.Space 2 (volume : Measure Fock.Momentum)) (w : NumberFormSpace) :
    varyingCreationLoad G w = ∫ k, ⟪annihilationField w k,G k⟫_ℂ := by
  change ⟪annihilationField w,G⟫_ℂ = _
  exact L2.inner_def _ _

theorem varyingCreationLoad_bound
    (G : Lp Fock.Space 2 (volume : Measure Fock.Momentum)) (w : NumberFormSpace) :
    ‖varyingCreationLoad G w‖ ≤
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput w)‖ * ‖G‖ := by
  have hn : ‖annihilationField w‖ =
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput w)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (annihilationField_norm_sq w)
  change ‖⟪annihilationField w,G⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm (annihilationField w) G).trans_eq (by rw [hn])

end WeakCoupling.Fock
