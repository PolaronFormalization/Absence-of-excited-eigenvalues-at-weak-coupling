module

public import WeakCoupling.Kernel.Construction.SourcePairingIntegral

/-!
# The integrated cutoff correction

The cutoff Schur correction is written as the integral of its diagonal term and iterated scalar kernel rows. This identity precedes the Fubini splitting into separate integrals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem cutoffCorrection_integrated_row (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (Λ : Analysis.PositiveCutoff) (P : Fock.Momentum) (f h : Fock.OneParticleSpace) :
    let v := Interaction.cutoffFormFactorL2 g Λ.val Λ.property
    let row := fun k =>
      (starRingEnd ℂ) (f k) * h k *
        ⟪Fock.oneParticleInclusion v,Cutoff.Inverse.y e (k-P) he Λ g hg hs (Fock.oneParticleInclusion v)⟫_ℂ +
      (starRingEnd ℂ) (f k) * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        (∫ l, h l * (Froehlich.Signed.cutoffFormFactor g Λ.val l : ℂ) * cutoffThresholdKernelJ e he g hg hs Λ P (k-P) (l-P))
    Integrable row volume ∧
      ⟪(Fock.Coupling.oneToHigh v f : Fock.Space),
        Cutoff.Inverse.x e he Λ g hg hs P (Fock.Coupling.oneToHigh v h : Fock.Space)⟫_ℂ = ∫ k, row k := by
  intro v row
  let z := PullThrough.Source.cutoffXNumber e he g hg hs Λ P (Fock.Coupling.oneToHigh v h)
  have hphys : Fock.numberFormEmbedding z =
      Cutoff.Inverse.x e he Λ g hg hs P (Fock.Coupling.oneToHigh v h : Fock.Space) :=
    PullThrough.Source.cutoffXNumber_physical e he g hg hs Λ P (Fock.Coupling.oneToHigh v h)
  have ht := oneToHighMap_pairing_integral v f z
  rw [hphys] at ht
  have hr : (fun k => (starRingEnd ℂ) (f k) *
      ⟪Fock.oneParticleInclusion v,Fock.annihilationField z k⟫_ℂ) =ᵐ[volume] row := by
    dsimp only [v,z]
    filter_upwards [cutoffOneToHighSolution_field e he g hg hs Λ P h] with k hk
    have hY := cutoffExtendedResolvent_pairing 1 e (k-P) he Λ g hg hs
      (Fock.oneParticleInclusion v)
      (Fock.oneParticleInclusion h-Cutoff.Inverse.x e he Λ g hg hs P (Fock.Coupling.oneToHigh v h : Fock.Space))
    change ⟪Fock.oneParticleInclusion v,Cutoff.Inverse.y e (k-P) he Λ g hg hs _⟫_ℂ =
      ⟪Cutoff.Inverse.y e (k-P) he Λ g hg hs (Fock.oneParticleInclusion v),_⟫_ℂ at hY
    rw [cutoffThresholdSourceVector_eq_Y] at hY
    have hq := (cutoffGroundSource_kernel_pairing e he g hg hs Λ P (k-P) h).2
    rw [hk,inner_add_right,inner_smul_right,inner_smul_right,hY,hq,
      ←cutoffThresholdSourceVector_eq_Y e he g hg hs Λ (k-P)]
    dsimp only [row]
    ring
  exact ⟨ht.1.congr hr,ht.2.trans (integral_congr_ae hr)⟩

end WeakCoupling.Kernel.Construction
