module

public import WeakCoupling.GroundSource.Identity.CutoffDual
public import WeakCoupling.PullThrough.Source.SourceConvergence
public import WeakCoupling.Cutoff.Inverse.CorrectionError
public import WeakCoupling.Kernel.Construction.FormCorrectionKinetic

/-!
# The norm limit of the left source functional

The left side of the cutoff one-particle source identity converges in the complete
conjugate dual. Every cutoff in this limit uses the same reference energy.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.GroundSource.Identity

private theorem apply_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Analysis.PositiveCutoff → E →L[ℂ] E) (S : E →L[ℂ] E)
    (v : Analysis.PositiveCutoff → E) (w : E)
    (hT : Tendsto T atTop (𝓝 S)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun Λ => T Λ (v Λ)) atTop (𝓝 (S w)) :=
  (((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).continuous₂).tendsto (S,w)).comp (hT.prodMk_nhds hv)

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem cutoff_one_energy_tendsto :
    Tendsto (GroundSource.cutoffOneEnergy e he g hg hs) atTop (𝓝 (GroundSource.oneEnergy e he g hg hs)) := by
  let B : Hamiltonian.HighEnergySpace (-(0 : Fock.Momentum)) 1 →L[ℂ] Energy.OneParticleSpace 0 :=
    (Energy.oneParticleProjection 0).comp
      ((Hamiltonian.HighEnergySpace 0 1).subtypeL.comp (Cutoff.Inverse.highEnergyCoordinateChange 0 (-(0 : Fock.Momentum)) 1))
  exact (B.continuous.tendsto (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs)).comp
    (PullThrough.Source.cutoffEnergy_tendsto e 0 he g hg hs)

def leftEnergy : Energy.OneParticleSpace 0 :=
  (1-(((1+e : ℝ) : ℂ) • Feshbach.massOperator 0)-Cutoff.Inverse.singularSchurCorrection e 0 he g hg hs)
    (GroundSource.oneEnergy e he g hg hs)

def leftLoad : Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) := innerSLFlip ℂ (leftEnergy e he g hg hs)

theorem cutoff_left_energy_tendsto :
    Tendsto (cutoffLeftEnergy e he g hg hs) atTop (𝓝 (leftEnergy e he g hg hs)) := by
  have hf := cutoff_one_energy_tendsto e he g hg hs
  let K : Energy.OneParticleSpace 0 →L[ℂ] Energy.OneParticleSpace 0 :=
    1-(((1+e : ℝ) : ℂ) • Feshbach.massOperator 0)
  have hfree := (K.continuous.tendsto (GroundSource.oneEnergy e he g hg hs)).comp hf
  have hD := apply_tendsto (Cutoff.Inverse.schurCorrection e 0 he g hg hs)
    (Cutoff.Inverse.singularSchurCorrection e 0 he g hg hs)
    (GroundSource.cutoffOneEnergy e he g hg hs) (GroundSource.oneEnergy e he g hg hs)
    (Cutoff.Inverse.schurCorrection_tendsto e 0 he g hg hs) hf
  have hlim := hfree.sub hD
  simp only [Function.comp_def] at hlim
  have hfun : (fun Λ : Analysis.PositiveCutoff => K (GroundSource.cutoffOneEnergy e he g hg hs Λ) -
      Cutoff.Inverse.schurCorrection e 0 he g hg hs Λ (GroundSource.cutoffOneEnergy e he g hg hs Λ)) =
      cutoffLeftEnergy e he g hg hs := by
    funext Λ
    rfl
  have htarget : K (GroundSource.oneEnergy e he g hg hs) -
      Cutoff.Inverse.singularSchurCorrection e 0 he g hg hs (GroundSource.oneEnergy e he g hg hs) =
      leftEnergy e he g hg hs := rfl
  rw [hfun,htarget] at hlim
  exact hlim

theorem cutoff_left_load_tendsto :
    Tendsto (fun Λ : Analysis.PositiveCutoff => innerSLFlip ℂ (cutoffLeftEnergy e he g hg hs Λ))
      atTop (𝓝 (leftLoad e he g hg hs)) := by
  let R : Energy.OneParticleSpace 0 →L[ℂ] Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) := innerSLFlip ℂ
  exact (R.continuous.tendsto (leftEnergy e he g hg hs)).comp
    (cutoff_left_energy_tendsto e he g hg hs)

theorem left_load_kinetic_pairing (w : Energy.OneParticleSpace 0) :
    Integrable (fun k : Fock.Momentum => ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) volume ∧
    leftLoad e he g hg hs w =
      (∫ k : Fock.Momentum, ((‖k‖^2-e : ℝ) : ℂ)*
        (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) -
      ⟪w,Cutoff.Inverse.singularSchurCorrection e 0 he g hg hs (GroundSource.oneEnergy e he g hg hs)⟫_ℂ := by
  have h := Kernel.Construction.oneParticle_threshold_free_integral e 0 w (GroundSource.oneEnergy e he g hg hs)
  simp only [sub_zero] at h
  refine ⟨h.1,?_⟩
  change ⟪w,leftEnergy e he g hg hs⟫_ℂ = _
  simp only [leftEnergy,sub_apply,one_apply_eq_self,smul_apply,inner_sub_right,
    inner_smul_right,Kernel.Construction.onePhononMassOperator_pairing]
  rw [h.2]

end WeakCoupling.GroundSource.Identity
