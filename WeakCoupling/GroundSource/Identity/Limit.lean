module

public import WeakCoupling.GroundSource.Identity.LeftNormLimit
public import WeakCoupling.GroundSource.Identity.CutoffLoadIdentification
public import WeakCoupling.Kernel.Construction.FormCorrectionSingular

/-!
# Passing the source identity to the limit

Norm limits along cofinal positive natural cutoffs identify the two singular source
functionals. The equality is obtained in the weighted one-particle dual.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.GroundSource.Identity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem source_dual_identity : leftLoad e he g hg hs = rightLoad e he g hg hs := by
  have hl : Tendsto (fun n : ℕ => innerSLFlip ℂ
      (cutoffLeftEnergy e he g hg hs (Analysis.positiveNatCutoff n))) atTop
      (𝓝 (leftLoad e he g hg hs)) :=
    (cutoff_left_load_tendsto e he g hg hs).comp Analysis.positiveNatCutoff_tendsto
  have hright : Tendsto
      (fun n : ℕ => cutoffWeightedRightLoad e he g hg hs (Analysis.positiveNatCutoff n))
      atTop (𝓝 (leftLoad e he g hg hs)) :=
    hl.congr' (Eventually.of_forall (fun n =>
      cutoff_weighted_dual_identity e he g hg hs (Analysis.positiveNatCutoff n)))
  exact tendsto_nhds_unique hright (weighted_right_load_tendsto_sequence e he g hg hs)

theorem source_pairing (w : Energy.OneParticleSpace 0) :
    Integrable (fun k : Fock.Momentum => ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) volume ∧
    Integrable (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
      (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ))) volume ∧
    (∫ k : Fock.Momentum, ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) -
      ⟪w,Cutoff.Inverse.singularSchurCorrection e 0 he g hg hs (GroundSource.oneEnergy e he g hg hs)⟫_ℂ =
      ∫ k, (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ)) := by
  have hl := left_load_kinetic_pairing e he g hg hs w
  have hr := right_load_integral e he g hg hs w
  have h := congrArg (fun F : Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) => F w)
    (source_dual_identity e he g hg hs)
  exact ⟨hl.1,hr.1,hl.2.symm.trans (h.trans hr.2)⟩

theorem threshold_source_dual_identity (hquarter : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8) :
    innerSLFlip ℂ ((1-(((1+e : ℝ) : ℂ) • Feshbach.massOperator 0)-
      Feshbach.correction g e 0 0 hquarter heLower he.2 (by norm_num) hquadratic)
        (GroundSource.oneEnergy e he g hg hs)) = rightLoad e he g hg hs := by
  have h := source_dual_identity e he g hg hs
  unfold leftLoad leftEnergy at h
  rw [Kernel.Construction.singularEnergySchurCorrection_eq_threshold e 0 he g hg hs hquarter heLower hquadratic] at h
  exact h

theorem threshold_source_pairing (hquarter : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8) (w : Energy.OneParticleSpace 0) :
    Integrable (fun k : Fock.Momentum => ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) volume ∧
    Integrable (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
      (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ))) volume ∧
    (∫ k : Fock.Momentum, ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) -
      ⟪w,Feshbach.correction g e 0 0 hquarter heLower he.2 (by norm_num) hquadratic
        (GroundSource.oneEnergy e he g hg hs)⟫_ℂ =
      ∫ k, (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ)) := by
  have h := source_pairing e he g hg hs w
  rw [Kernel.Construction.singularEnergySchurCorrection_eq_threshold e 0 he g hg hs hquarter heLower hquadratic] at h
  exact h

end WeakCoupling.GroundSource.Identity
