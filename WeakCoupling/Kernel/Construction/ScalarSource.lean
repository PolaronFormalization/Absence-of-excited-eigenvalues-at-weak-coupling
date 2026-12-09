module

public import WeakCoupling.Kernel.Construction.ScalarPairing
public import WeakCoupling.Kernel.Construction.ScalarSymmetry
public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.PullThrough.Source.CutoffIdentity

/-!
# The scalar source identity

The weak equation for the cutoff source solution gives its pairing with any one-particle test vector as an ordinary absolutely convergent scalar integral.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem number_oneParticle_pairing_integral (f : Fock.OneParticleSpace) (z : Fock.NumberFormSpace) :
    Integrable (fun k => f k * ⟪Fock.annihilationField z k,Fock.vacuum⟫_ℂ) volume ∧
    ⟪Fock.numberFormEmbedding z,Fock.oneParticleInclusion f⟫_ℂ =
      ∫ k, f k * ⟪Fock.annihilationField z k,Fock.vacuum⟫_ℂ := by
  have h := PullThrough.Operator.smearedCreation_test_integral f (Fock.Core.numberLift Interaction.vacuumCore) z
  rw [Fock.Core.numberLift_embedding,Interaction.creationRestriction_vacuum] at h
  have he (k : Fock.Momentum) :
      (starRingEnd ℂ) ((starRingEnd ℂ) (f k) * ⟪Fock.vacuum,Fock.annihilationField z k⟫_ℂ) =
        f k * ⟪Fock.annihilationField z k,Fock.vacuum⟫_ℂ := by
    simp only [map_mul,Complex.conj_conj,inner_conj_symm]
  constructor
  · have hc : Integrable (fun k => (starRingEnd ℂ)
        ((starRingEnd ℂ) (f k) * ⟪Fock.vacuum,Fock.annihilationField z k⟫_ℂ)) volume :=
      h.1.mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable h.1.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun k => le_of_eq (Complex.norm_conj _)))
    exact hc.congr (Filter.Eventually.of_forall he)
  · have hi := congrArg (starRingEnd ℂ) h.2
    rw [←integral_conj] at hi
    have hi' := (integral_congr_ae (Filter.Eventually.of_forall he)).symm.trans hi
    simpa only [Complex.star_def,inner_conj_symm] using hi'.symm

theorem cutoffGroundSource_oneParticle_pairing (e : ℝ) (q : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Λ : Analysis.PositiveCutoff)
    (f : Fock.OneParticleSpace) :
    Integrable (fun k => f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
      ⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
        Cutoff.Inverse.z e (q+k) he Λ g hg hs Fock.vacuum⟫_ℂ) volume ∧
    ⟪cutoffThresholdSourceVector e he g hg hs Λ q,Fock.oneParticleInclusion f⟫_ℂ =
      ∫ k, f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        ⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.z e (q+k) he Λ g hg hs Fock.vacuum⟫_ℂ := by
  have h := number_oneParticle_pairing_integral f (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ)
  have hphysical : Fock.numberFormEmbedding (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) =
      cutoffThresholdSourceVector e he g hg hs Λ q :=
    Energy.numberCoordinates_intertwines (-q) _
  have hrow : (fun k => f k * ⟪Fock.annihilationField (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) k,
      Fock.vacuum⟫_ℂ) =ᵐ[volume] (fun k => f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        ⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.z e (q+k) he Λ g hg hs Fock.vacuum⟫_ℂ) := by
    filter_upwards [PullThrough.Source.cutoff_pull_through e q he g hg hs Λ] with k hk
    rw [hk,inner_smul_left,Complex.conj_ofReal]
    have hp : ⟪Cutoff.Inverse.z e (q+k) he Λ g hg hs
        (Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q),Fock.vacuum⟫_ℂ =
      ⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
        Cutoff.Inverse.z e (q+k) he Λ g hg hs Fock.vacuum⟫_ℂ :=
      (cutoffExtendedResolvent_pairing 0 e (q+k) he Λ g hg hs
        (Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q) Fock.vacuum).symm
    change f k * ((Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
      ⟪Cutoff.Inverse.z e (q+k) he Λ g hg hs
        (Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q),Fock.vacuum⟫_ℂ) = _
    rw [hp]
    ring
  rw [hphysical] at h
  exact ⟨h.1.congr hrow,h.2.trans (integral_congr_ae hrow)⟩

end WeakCoupling.Kernel.Construction
