module

public import WeakCoupling.Kernel.Construction.ScalarCreation
public import WeakCoupling.PullThrough.Operator.CoreTesting

/-!
# Pairing a creation vector with an annihilation field

On the number domain, the one-particle to high-sector creation pairing equals an absolutely integrable scalar pairing with the annihilation field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem oneToHighMap_pairing_integral (v f : Fock.OneParticleSpace) (z : Fock.NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k)*⟪Fock.oneParticleInclusion v,Fock.annihilationField z k⟫_ℂ) volume ∧
    ⟪(Fock.Coupling.oneToHigh v f : Fock.Space),Fock.numberFormEmbedding z⟫_ℂ =
      ∫ k, (starRingEnd ℂ) (f k)*⟪Fock.oneParticleInclusion v,Fock.annihilationField z k⟫_ℂ := by
  have h := PullThrough.Operator.smearedCreation_test_integral f (Fock.numberOneParticleLift v) z
  have hc : Fock.Field.creationRestriction f (Fock.numberOneParticleLift v) = (Fock.Coupling.oneToHigh v f : Fock.Space) := by
    rw [←Fock.Coupling.oneToHigh_eq_creation,Fock.Coupling.oneToHigh_exchange]
  constructor
  · simpa only [Fock.numberFormEmbedding_oneParticleLift] using h.1
  · have he := h.2
    rw [Fock.numberFormEmbedding_oneParticleLift,hc] at he
    exact he.symm

end WeakCoupling.Kernel.Construction
