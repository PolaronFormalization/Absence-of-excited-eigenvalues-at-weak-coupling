module

public import WeakCoupling.Cutoff.Domain.NumberInverse
public import WeakCoupling.Interaction.Cutoff
public import WeakCoupling.Hamiltonian.Basic

/-!
# A small relative field after a large shift

Composing the regularized field with a sufficiently shifted free inverse gives a bounded
operator with norm less than one. The shift can be chosen for each finite cutoff,
providing the contraction required for a Neumann inverse.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Domain

def freeShiftRelativeField (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) (f : Fock.OneParticleSpace) :
    Fock.Space →L[ℂ] Fock.Space :=
  (Fock.Field.fieldRestriction f).comp (freeShiftNumberInverse P c hc)

theorem freeShiftRelativeField_norm_le (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) (f : Fock.OneParticleSpace) :
    ‖freeShiftRelativeField P c hc f‖ ≤ 2*‖f‖*(Real.sqrt c)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖Fock.Field.fieldRestriction f (freeShiftNumberInverse P c hc u)‖ ≤ _
  calc
    _ ≤ 2*‖f‖*‖freeShiftNumberInverse P c hc u‖ := Interaction.fieldRestriction_bound f _
    _ ≤ 2*‖f‖*((Real.sqrt c)⁻¹*‖u‖) := mul_le_mul_of_nonneg_left
      (freeShiftNumberInverse_norm_le P c hc u) (by positivity)
    _ = _ := by ring

theorem finiteField_shift_choice (f : Fock.OneParticleSpace) (b : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ b<c ∧ 2*‖f‖*(Real.sqrt c)⁻¹<1/2 := by
  let c := (4*‖f‖+1)^2+|b|+1
  have hc : 1 ≤ c := by dsimp only [c]; nlinarith [sq_nonneg (4*‖f‖+1),abs_nonneg b]
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hb : b<c := by
    have hab : b ≤ |b| := le_abs_self b
    dsimp only [c]
    nlinarith [sq_nonneg (4*‖f‖+1)]
  have hroot : 4*‖f‖+1 ≤ Real.sqrt c :=
    Real.le_sqrt_of_sq_le (by dsimp only [c]; nlinarith [abs_nonneg b])
  refine ⟨c,hc,hb,?_⟩
  rw [←div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr hcpos)).mpr
  nlinarith [norm_nonneg f]

theorem neumann_shift_exists (g : ℝ) (P : Fock.Momentum)
    (Λ : Analysis.PositiveCutoff) (b : ℝ) :
    ∃ c : ℝ, ∃ hc : 1 ≤ c, b<c ∧
      ‖freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)‖<1/2 := by
  obtain ⟨c,hc,hb,hsmall⟩ := finiteField_shift_choice (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) b
  exact ⟨c,hc,hb,(freeShiftRelativeField_norm_le P c hc _).trans_lt hsmall⟩

end WeakCoupling.Cutoff.Domain
