module

public import WeakCoupling.PullThrough.Operator.CoreScalarTests

/-!
# Adjoint pairings for the limiting source

The limiting physical source belongs to the square-root-number domain. Smeared creation
and annihilation adjointness identifies the limiting creation pairing with its
annihilation field.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem localCreation_source_test (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w F : Fock.NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (chi k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField F k⟫_ℂ)
      ((volume : Measure Fock.Momentum).restrict K) ∧
    (∫ k in K, (starRingEnd ℂ) (chi k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField F k⟫_ℂ)=
      ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) w,Fock.numberFormEmbedding F⟫_ℂ := by
  let chiG := localScalarTestExtension K hK chi
  obtain ⟨hi,heq⟩ := smearedCreation_test_integral chiG w F
  have hAE : (fun k => (starRingEnd ℂ) (chiG k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField F k⟫_ℂ)
      =ᵐ[(volume : Measure Fock.Momentum).restrict K]
      (fun k => (starRingEnd ℂ) (chi k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField F k⟫_ℂ) := by
    filter_upwards [localScalarTestExtension_restrict_ae K hK chi] with k hk
    rw [hk]
  refine ⟨hi.restrict.congr hAE,?_⟩
  calc
    _ = ∫ k in K, (starRingEnd ℂ) (chiG k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField F k⟫_ℂ :=
      integral_congr_ae hAE.symm
    _ = ∫ k, (starRingEnd ℂ) (chiG k)*⟪Fock.numberFormEmbedding w,Fock.annihilationField F k⟫_ℂ :=
      localScalarTestExtension_integral_restrict K hK chi _
    _ = _ := heq

end WeakCoupling.PullThrough.Operator
