module

public import WeakCoupling.Kernel.Construction.ScalarSource
public import WeakCoupling.Kernel.Construction.SourcePullThrough
public import WeakCoupling.PullThrough.Source.ProjectionConvention

/-!
# The source pairing through its field

For each fixed momentum, the remaining cutoff source pairing is expressed through the annihilation field of the high-sector inverse solution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem cutoffXSource_pairing_field (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (Λ : Analysis.PositiveCutoff) (P q : Fock.Momentum) :
    ∀ᵐ k ∂volume,
      ⟪Fock.annihilationField (PullThrough.Source.projectedCutoffXNumber e he g hg hs Λ P
        (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ)) k,
        Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)⟫_ℂ =
      (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        (⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.z e (q+k) he Λ g hg hs
            (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ -
        ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.x e he Λ g hg hs P
            (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ) := by
  let b := Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q
  let hq := cutoffThresholdSourceVector e he g hg hs Λ q
  let v := Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
  have hN : Fock.numberFormEmbedding (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) = hq :=
    Energy.numberCoordinates_intertwines (-q) _
  have hpt := PullThrough.Source.projectedCutoffX_pull_through e he g hg hs Λ P
    (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ)
  rw [hN] at hpt
  filter_upwards [hpt,PullThrough.Source.cutoff_pull_through e q he g hg hs Λ] with k hp hk
  change Fock.annihilationField (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) k =
    (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.z e (q+k) he Λ g hg hs b at hk
  let hr := cutoffThresholdSourceVector e he g hg hs Λ (k-P)
  have hY : ⟪Cutoff.Inverse.y e (k-P) he Λ g hg hs
      (Fock.annihilationField (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) k -
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.x e he Λ g hg hs P hq),v⟫_ℂ =
      ⟪Fock.annihilationField (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) k -
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.x e he Λ g hg hs P hq,hr⟫_ℂ := by
    have h := (cutoffExtendedResolvent_pairing 1 e (k-P) he Λ g hg hs
      (Fock.annihilationField (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) k -
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.x e he Λ g hg hs P hq) v).symm
    change _ = ⟪_,Cutoff.Inverse.y e (k-P) he Λ g hg hs v⟫_ℂ at h
    rw [cutoffThresholdSourceVector_eq_Y] at h
    exact h
  have hZ : ⟪Cutoff.Inverse.z e (q+k) he Λ g hg hs b,hr⟫_ℂ =
      ⟪b,Cutoff.Inverse.z e (q+k) he Λ g hg hs hr⟫_ℂ :=
    (cutoffExtendedResolvent_pairing 0 e (q+k) he Λ g hg hs b hr).symm
  have hX : ⟪Cutoff.Inverse.x e he Λ g hg hs P hq,hr⟫_ℂ =
      ⟪hq,Cutoff.Inverse.x e he Λ g hg hs P hr⟫_ℂ :=
    (cutoffExtendedResolvent_pairing 2 e (-P) he Λ g hg hs hq hr).symm
  change ⟪_,v⟫_ℂ = _
  rw [hp,hY,hk,inner_sub_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,hZ,hX]
  ring

end WeakCoupling.Kernel.Construction
