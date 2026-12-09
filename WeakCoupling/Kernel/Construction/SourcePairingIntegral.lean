module

public import WeakCoupling.Kernel.Construction.SourcePairingField

/-!
# The source pairing as a scalar integral

The high-sector source pairing is converted to an absolutely integrable scalar integral. Substituting the field identities yields the scalar kernel expression.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem oneToHighMap_reverse_pairing_integral (v f : Fock.OneParticleSpace) (z : Fock.NumberFormSpace) :
    Integrable (fun k => f k * ⟪Fock.annihilationField z k,Fock.oneParticleInclusion v⟫_ℂ) volume ∧
    ⟪Fock.numberFormEmbedding z,(Fock.Coupling.oneToHigh v f : Fock.Space)⟫_ℂ =
      ∫ k, f k * ⟪Fock.annihilationField z k,Fock.oneParticleInclusion v⟫_ℂ := by
  have h := oneToHighMap_pairing_integral v f z
  have he (k : Fock.Momentum) :
      (starRingEnd ℂ) ((starRingEnd ℂ) (f k) * ⟪Fock.oneParticleInclusion v,Fock.annihilationField z k⟫_ℂ) =
        f k * ⟪Fock.annihilationField z k,Fock.oneParticleInclusion v⟫_ℂ := by
    simp only [map_mul,Complex.conj_conj,inner_conj_symm]
  constructor
  · have hc : Integrable (fun k => (starRingEnd ℂ)
        ((starRingEnd ℂ) (f k) * ⟪Fock.oneParticleInclusion v,Fock.annihilationField z k⟫_ℂ)) volume :=
      h.1.mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable h.1.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun k => le_of_eq (Complex.norm_conj _)))
    exact hc.congr (Filter.Eventually.of_forall he)
  · have hi := congrArg (starRingEnd ℂ) h.2
    rw [←integral_conj] at hi
    have hi' := hi.trans (integral_congr_ae (Filter.Eventually.of_forall he))
    simpa only [inner_conj_symm] using hi'

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Λ : Analysis.PositiveCutoff)

theorem cutoffGroundSource_high_pairing (P q : Fock.Momentum) (f : Fock.OneParticleSpace) :
    Integrable (fun k => f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
      (⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
        Cutoff.Inverse.z e (q+k) he Λ g hg hs (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ -
      ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
        Cutoff.Inverse.x e he Λ g hg hs P (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ)) volume ∧
    ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
      Cutoff.Inverse.x e he Λ g hg hs P
        (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) f : Fock.Space)⟫_ℂ =
      ∫ k, f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        (⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.z e (q+k) he Λ g hg hs (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ -
        ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.x e he Λ g hg hs P (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ) := by
  let z := PullThrough.Source.projectedCutoffXNumber e he g hg hs Λ P (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ)
  have hN : Fock.numberFormEmbedding (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ) =
      cutoffThresholdSourceVector e he g hg hs Λ q := Energy.numberCoordinates_intertwines (-q) _
  have hphys : Fock.numberFormEmbedding z =
      Cutoff.Inverse.x e he Λ g hg hs P (cutoffThresholdSourceVector e he g hg hs Λ q) := by
    rw [show Fock.numberFormEmbedding z = Cutoff.Inverse.x e he Λ g hg hs P
      (Fock.numberFormEmbedding (PullThrough.Source.cutoffNumberVector e q he g hg hs Λ)) from
        PullThrough.Source.projectedCutoffXNumber_physical e he g hg hs Λ P _,hN]
  have h := oneToHighMap_reverse_pairing_integral (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) f z
  rw [hphys] at h
  have hf : (fun k : Fock.Momentum => f k) =ᵐ[volume] (fun k => f k) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have hr := hf.mul (cutoffXSource_pairing_field e he g hg hs Λ P q)
  simp only [Pi.mul_def,←mul_assoc] at hr
  have hsym := cutoffExtendedResolvent_pairing 2 e (-P) he Λ g hg hs
    (cutoffThresholdSourceVector e he g hg hs Λ q)
    (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) f : Fock.Space)
  exact ⟨h.1.congr hr,hsym.trans (h.2.trans (integral_congr_ae hr))⟩

theorem cutoffGroundSource_kernel_pairing (P q : Fock.Momentum) (f : Fock.OneParticleSpace) :
    Integrable (fun k => f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
      cutoffThresholdKernelJ e he g hg hs Λ P q (k-P)) volume ∧
    ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
      Fock.oneParticleInclusion f - Cutoff.Inverse.x e he Λ g hg hs P
        (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) f : Fock.Space)⟫_ℂ =
      ∫ k, f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) * cutoffThresholdKernelJ e he g hg hs Λ P q (k-P) := by
  have hS := cutoffGroundSource_oneParticle_pairing e q he g hg hs Λ f
  have hH := cutoffGroundSource_high_pairing e he g hg hs Λ P q f
  have hrow : (fun k =>
      f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        ⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.z e (q+k) he Λ g hg hs Fock.vacuum⟫_ℂ -
      f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        (⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.z e (q+k) he Λ g hg hs (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ -
        ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
          Cutoff.Inverse.x e he Λ g hg hs P (cutoffThresholdSourceVector e he g hg hs Λ (k-P))⟫_ℂ)) =ᵐ[volume]
      (fun k => f k * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) * cutoffThresholdKernelJ e he g hg hs Λ P q (k-P)) := by
    exact Filter.Eventually.of_forall fun k => by
      dsimp only [cutoffThresholdKernelJ]
      rw [show P+q+(k-P)=q+k by abel,map_sub,inner_sub_right]
      ring
  constructor
  · exact (hS.1.sub hH.1).congr hrow
  · rw [inner_sub_right,hS.2,hH.2,←integral_sub hS.1 hH.1]
    exact integral_congr_ae hrow

end WeakCoupling.Kernel.Construction
