module

public import WeakCoupling.Kernel.Construction.FormSplit
public import WeakCoupling.Kernel.Construction.FormKernelLimit
public import WeakCoupling.Kernel.Construction.FormCorrectionLimit
public import WeakCoupling.Kernel.Construction.FormCorrectionSingular

/-!
# The kernel formula for the singular correction

The form-norm limit of cutoff Schur corrections and the dominated limits of their scalar integrals agree. This identifies the singular correction with its diagonal and double-kernel terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum)

theorem singularEnergySchurCorrection_kernel_formula (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace P) :
    ⟪f,Cutoff.Inverse.singularSchurCorrection e P he g hg hs h⟫_ℂ =
      (∫ k, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k) *
        (-(Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs : ℂ)) * Energy.oneParticleEmbedding P h k) +
      ∫ x : Fock.Momentum × Fock.Momentum, thresholdJProduct e he g hg hs P f h x ∂volume.prod volume := by
  have hD := cutoffThresholdDiagonal_integral_tendsto e he g hg hs P
    (Energy.oneParticleEmbedding P f) (Energy.oneParticleEmbedding P h)
  have hJ := cutoffThresholdKernel_integral_tendsto e he g hg hs P hP f h
  have hEq (Λ : Analysis.PositiveCutoff) :
      ⟪f,Cutoff.Inverse.schurCorrection e P he g hg hs Λ h⟫_ℂ =
        (∫ k, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k) *
          cutoffThresholdDiagonal e he g hg hs Λ (k-P) * Energy.oneParticleEmbedding P h k) +
        ∫ x : Fock.Momentum × Fock.Momentum, cutoffThresholdJProduct e he g hg hs P Λ f h x ∂volume.prod volume := by
    rw [cutoffEnergySchurCorrection_creation_pairing]
    exact (cutoffCorrection_split_integrals e he g hg hs P hP Λ f h).2.2
  have hScalar := (hD.add hJ).congr' (Eventually.of_forall (fun Λ => (hEq Λ).symm))
  exact tendsto_nhds_unique (cutoffEnergySchurCorrection_pairing_tendsto e P he g hg hs f h) hScalar

theorem thresholdCorrection_kernel_formula (hP : ‖P‖ ≤ 1/4)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (f h : Energy.OneParticleSpace P) :
    ⟪f,Feshbach.correction g e 0 P hquarter heLower he.2 (by norm_num) hquadratic h⟫_ℂ =
      (∫ k, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k) *
        (-(Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs : ℂ)) * Energy.oneParticleEmbedding P h k) +
      ∫ x : Fock.Momentum × Fock.Momentum, thresholdJProduct e he g hg hs P f h x ∂volume.prod volume := by
  rw [←singularEnergySchurCorrection_eq_threshold e P he g hg hs hquarter heLower hquadratic]
  exact singularEnergySchurCorrection_kernel_formula e he g hg hs P hP f h

end WeakCoupling.Kernel.Construction
