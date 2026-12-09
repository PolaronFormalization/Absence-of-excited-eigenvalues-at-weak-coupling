module

public import WeakCoupling.Kernel.Construction.FormCorrectionLimit
public import WeakCoupling.Kernel.Construction.FormCorrectionSingular

/-!
# The threshold correction as a cutoff limit

The limiting correction is identified with the one-particle threshold Schur correction, both before and after transport to a fixed energy space.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (P0 P : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)
  (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
  (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8)

theorem singularCommonSchurCorrection_eq_threshold :
    Cutoff.Convergence.singularSchurCorrection e P0 P he g hg hs =
      Cutoff.Convergence.schurPullback (E := Energy.OneParticleSpace P0) (H := Energy.OneParticleSpace P)
        (Cutoff.Convergence.oneParticleChange P P0)
        (Feshbach.correction g e 0 P hquarter heLower he.2 (by norm_num) hquadratic) := by
  unfold Cutoff.Convergence.singularSchurCorrection
  rw [singularEnergySchurCorrection_eq_threshold e P he g hg hs hquarter heLower hquadratic]

theorem cutoffCommonSchurCorrection_tendsto_threshold :
    Tendsto (Cutoff.Convergence.schurCorrection e P0 P he g hg hs) atTop
      (𝓝 (Cutoff.Convergence.schurPullback (E := Energy.OneParticleSpace P0) (H := Energy.OneParticleSpace P)
        (Cutoff.Convergence.oneParticleChange P P0)
        (Feshbach.correction g e 0 P hquarter heLower he.2 (by norm_num) hquadratic))) := by
  have h := cutoffCommonSchurCorrection_tendsto e P0 P he g hg hs
  rw [singularCommonSchurCorrection_eq_threshold e P0 P he g hg hs hquarter heLower hquadratic] at h
  exact h

theorem cutoffEnergySchurCorrection_pairing_tendsto_threshold (f h : Energy.OneParticleSpace P) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => ⟪f,Cutoff.Inverse.schurCorrection e P he g hg hs Λ h⟫_ℂ)
      atTop (𝓝 ⟪f,Feshbach.correction g e 0 P hquarter heLower he.2 (by norm_num) hquadratic h⟫_ℂ) := by
  have hlim := cutoffEnergySchurCorrection_pairing_tendsto e P he g hg hs f h
  rw [singularEnergySchurCorrection_eq_threshold e P he g hg hs hquarter heLower hquadratic] at hlim
  exact hlim

end WeakCoupling.Kernel.Construction
