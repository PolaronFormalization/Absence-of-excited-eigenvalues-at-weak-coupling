module

public import WeakCoupling.Cutoff.Domain.RelativeField
public import WeakCoupling.Cutoff.Domain.HighFreeInverse
public import WeakCoupling.Cutoff.Domain.FreeGraph
public import WeakCoupling.Analysis.Operators.Inverse

/-!
# The relative field on high sectors

The compressed regularized field composed with a shifted high-sector free inverse is a
strict contraction for a sufficiently large shift. Its Neumann inverse produces a
candidate solution in the high-sector free domain.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Domain

def highShiftRelativeField (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) (n : ℕ) (f : Fock.OneParticleSpace) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (Hamiltonian.highSectorProject n).comp ((Fock.Field.fieldRestriction f).comp
    ((freeShiftNumberInverse P c hc).comp (Hamiltonian.HighSectorSpace n).subtypeL))

theorem highShiftRelativeField_norm_le (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) (n : ℕ) (f : Fock.OneParticleSpace) :
    ‖highShiftRelativeField P c hc n f‖ ≤ 2*‖f‖*(Real.sqrt c)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖Fock.highSectorProjection n (Fock.Field.fieldRestriction f (freeShiftNumberInverse P c hc (u : Fock.Space)))‖ ≤ _
  calc
    _ ≤ ‖Fock.Field.fieldRestriction f (freeShiftNumberInverse P c hc (u : Fock.Space))‖ := Fock.highSectorProjection_norm_le n _
    _ ≤ 2*‖f‖*‖freeShiftNumberInverse P c hc (u : Fock.Space)‖ := Interaction.fieldRestriction_bound f _
    _ ≤ 2*‖f‖*((Real.sqrt c)⁻¹*‖u‖) := mul_le_mul_of_nonneg_left
      (freeShiftNumberInverse_norm_le P c hc u) (by positivity)
    _ = _ := by ring

theorem high_neumann_shift_exists (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (b : ℝ) :
    ∃ c : ℝ, ∃ hc : 1 ≤ c, b<c ∧
      ‖highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)‖<1/2 := by
  obtain ⟨c,hc,hb,hsmall⟩ := finiteField_shift_choice (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) b
  exact ⟨c,hc,hb,(highShiftRelativeField_norm_le P c hc n _).trans_lt hsmall⟩

variable (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Λ : Analysis.PositiveCutoff) (c : ℝ) (hc : 1 ≤ c)

def highShiftFactorInverse : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  Analysis.Operators.neumannInverse (-(highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)))

def highShiftSolution (z : Hamiltonian.HighSectorSpace n) : Hamiltonian.HighSectorSpace n :=
  freeShiftHighInverse P c hc n (highShiftFactorInverse g P n Λ c hc z)

theorem highShiftSolution_mem_free (z : Hamiltonian.HighSectorSpace n) :
    (highShiftSolution g P n Λ c hc z : Fock.Space) ∈ (Energy.freeOperator P).domain :=
  freeShiftInverse_mem_free_domain P c hc _

include hc in
theorem highShiftFactorInverse_right
    (hsmall : ‖highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)‖<1/2) :
    (1+highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))*
      highShiftFactorInverse g P n Λ c hc=1 := by
  have hn : ‖-(highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))‖<1 :=
    (ContinuousLinearMap.opNorm_neg _).trans_lt (hsmall.trans (by norm_num))
  simpa only [highShiftFactorInverse,sub_neg_eq_add] using
    Analysis.Operators.neumannInverse_right (-(highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))) hn

end WeakCoupling.Cutoff.Domain
