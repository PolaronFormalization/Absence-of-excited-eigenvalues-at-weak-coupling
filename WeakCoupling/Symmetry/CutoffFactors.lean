module

public import WeakCoupling.Symmetry.Annihilation
public import WeakCoupling.Interaction.FormFactor

/-!
# Cutoff Factors

Reality and evenness of the signed closed-cutoff L² classes.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Symmetry

theorem cutoffFormFactor_even (g Λ : ℝ) (k : Fock.Momentum) :
    Froehlich.Signed.cutoffFormFactor g Λ (-k) = Froehlich.Signed.cutoffFormFactor g Λ k := by
  simp only [Froehlich.Signed.cutoffFormFactor, Froehlich.Signed.formFactor, norm_neg]

theorem cutoffFormFactorL2_conjugation (g Λ : ℝ) (hΛ : 0 < Λ) :
    _root_.Fock.oneParticleConjugation (Interaction.cutoffFormFactorL2 g Λ hΛ) = Interaction.cutoffFormFactorL2 g Λ hΛ := by
  apply Lp.ext
  filter_upwards [_root_.Fock.oneParticleConjugation_ae (Interaction.cutoffFormFactorL2 g Λ hΛ),
    Interaction.cutoffFormFactorL2_ae g Λ hΛ] with k hc hf
  rw [hc, hf, Complex.conj_ofReal]

theorem cutoffFormFactorL2_reflection (g Λ : ℝ) (hΛ : 0 < Λ) :
    reflectOnePhonon (Interaction.cutoffFormFactorL2 g Λ hΛ) = Interaction.cutoffFormFactorL2 g Λ hΛ := by
  apply Lp.ext
  have hn := Analysis.Measure.space_negation_preserving.quasiMeasurePreserving.ae (Interaction.cutoffFormFactorL2_ae g Λ hΛ)
  filter_upwards [reflectOnePhonon_ae (Interaction.cutoffFormFactorL2 g Λ hΛ),
    Interaction.cutoffFormFactorL2_ae g Λ hΛ, hn] with k hr hf hn
  rw [hr, hn, cutoffFormFactor_even, hf]

end WeakCoupling.Symmetry
