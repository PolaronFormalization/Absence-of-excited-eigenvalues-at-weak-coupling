module

public import MathPhys.QFT.Fock.Conjugation
public import WeakCoupling.Symmetry.FieldReflection

/-!
# Annihilation

Symmetry covariance of the maximal smeared annihilation operators, on their continuous
number-graph restrictions.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

def reflectOnePhonon (f : Fock.OneParticleSpace) : Fock.OneParticleSpace :=
  Lp.compMeasurePreserving (fun k : Fock.Momentum => -k) Analysis.Measure.space_negation_preserving f

theorem reflectOnePhonon_ae (f : Fock.OneParticleSpace) :
    reflectOnePhonon f =ᵐ[volume] (fun k => f (-k)) :=
  Lp.coeFn_compMeasurePreserving f Analysis.Measure.space_negation_preserving

theorem conjugation_commutes_real_smul (r : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (r • z) = r • (starRingEnd ℂ) z := by
  change (starRingEnd ℂ) ((r : ℂ) * z) = (r : ℂ) * (starRingEnd ℂ) z
  rw [map_mul, Complex.conj_ofReal]

theorem annihilationRestriction_conjugation (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.annihilationRestriction (_root_.Fock.oneParticleConjugation f) (numberConjugation x) =
      Energy.Domains.conjugation (Fock.Field.annihilationRestriction f x) := by
  rw [Fock.Field.annihilationRestriction_integral, Fock.Field.annihilationRestriction_integral]
  have hi := Fock.Field.annihilationRestriction_integrable f x
  have hc := ContinuousLinearMap.integral_comp_commSL conjugation_commutes_real_smul
    fockConjugationIsometry.toContinuousLinearMap hi
  change (∫ k : Fock.Momentum, (starRingEnd ℂ) (_root_.Fock.oneParticleConjugation f k) •
    Fock.annihilationField (numberConjugation x) k) = _
  change (∫ k : Fock.Momentum, Energy.Domains.conjugation ((starRingEnd ℂ) (f k) • Fock.annihilationField x k)) =
    Energy.Domains.conjugation (∫ k : Fock.Momentum, (starRingEnd ℂ) (f k) • Fock.annihilationField x k) at hc
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [_root_.Fock.oneParticleConjugation_ae f, annihilationField_conjugation_ae x] with k hf hx
  rw [hf, hx, starRingEnd_self_apply]
  simpa only [starRingEnd_self_apply] using
    (Energy.Domains.conjugation_smul ((starRingEnd ℂ) (f k)) (Fock.annihilationField x k)).symm

theorem annihilationRestriction_reflection (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.annihilationRestriction (reflectOnePhonon f) (numberReflection x) =
      Energy.Domains.reflection (Fock.Field.annihilationRestriction f x) := by
  rw [Fock.Field.annihilationRestriction_integral, Fock.Field.annihilationRestriction_integral]
  have hi := Fock.Field.annihilationRestriction_integrable f x
  have hneg := Analysis.Measure.space_negation_preserving.integrable_comp_of_integrable hi
  have hc := Energy.Domains.reflection.integral_comp_comm hneg
  calc
    _ = ∫ k : Fock.Momentum, Energy.Domains.reflection ((starRingEnd ℂ) (f (-k)) • Fock.annihilationField x (-k)) := by
      apply integral_congr_ae
      filter_upwards [reflectOnePhonon_ae f, annihilationField_reflection_ae x] with k hf hx
      rw [hf, hx, map_smul]
    _ = Energy.Domains.reflection (∫ k : Fock.Momentum, (starRingEnd ℂ) (f (-k)) • Fock.annihilationField x (-k)) := hc
    _ = _ := congrArg Energy.Domains.reflection
      (Analysis.Measure.space_negation_preserving.integral_comp (MeasurableEquiv.neg Fock.Momentum).measurableEmbedding
        (fun k => (starRingEnd ℂ) (f k) • Fock.annihilationField x k))

end WeakCoupling.Symmetry
