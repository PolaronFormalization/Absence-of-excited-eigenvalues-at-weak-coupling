module

public import WeakCoupling.Kernel.Construction.FormCorrectionPhysical
public import WeakCoupling.Cutoff.Convergence.SchurCorrections

/-!
# Convergence of the Schur correction

The cutoff Schur corrections converge in operator norm on a fixed one-particle energy space. Their sesquilinear pairings therefore converge while retaining the same physical input vectors.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Kernel.Construction

attribute [local irreducible] Cutoff.Inverse.schurCorrection Cutoff.Inverse.singularSchurCorrection
  Cutoff.Convergence.oneParticleChange

variable (e : ℝ) (P0 P : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem cutoffCommonSchurCorrection_creation_pairing (Λ : Analysis.PositiveCutoff)
    (f h : Energy.OneParticleSpace P0) :
    ⟪f,Cutoff.Convergence.schurCorrection e P0 P he g hg hs Λ h⟫_ℂ =
      ⟪(Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P0 f) : Fock.Space),
        Cutoff.Inverse.x e he Λ g hg hs P
          (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P0 h) : Fock.Space)⟫_ℂ := by
  rw [Cutoff.Convergence.schurCorrection_spec,cutoffEnergySchurCorrection_creation_pairing,
    Cutoff.Convergence.oneParticleChange_physical,Cutoff.Convergence.oneParticleChange_physical]

theorem singularCommonSchurCorrection_pairing (f h : Energy.OneParticleSpace P0) :
    ⟪f,Cutoff.Convergence.singularSchurCorrection e P0 P he g hg hs h⟫_ℂ =
      ⟪Cutoff.Convergence.oneParticleChange P P0 f,
        Cutoff.Inverse.singularSchurCorrection e P he g hg hs (Cutoff.Convergence.oneParticleChange P P0 h)⟫_ℂ := by
  unfold Cutoff.Convergence.singularSchurCorrection Cutoff.Convergence.schurPullback
  exact (Cutoff.Convergence.oneParticleChange P P0).adjoint_inner_right f
    (Cutoff.Inverse.singularSchurCorrection e P he g hg hs (Cutoff.Convergence.oneParticleChange P P0 h))

theorem cutoffCommonSchurCorrection_tendsto :
    Tendsto (Cutoff.Convergence.schurCorrection e P0 P he g hg hs) atTop
      (𝓝 (Cutoff.Convergence.singularSchurCorrection e P0 P he g hg hs)) := by
  have h := Cutoff.Convergence.schurCorrection_uniform_on_ball e P0 he g hg hs ‖P-P0‖ (norm_nonneg _)
  exact h.tendsto_at (show P ∈ {Q : Fock.Momentum | ‖Q-P0‖ ≤ ‖P-P0‖} from by
    change ‖P-P0‖ ≤ ‖P-P0‖
    exact le_rfl)

theorem cutoffEnergySchurCorrection_pairing_tendsto (f h : Energy.OneParticleSpace P) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => ⟪f,Cutoff.Inverse.schurCorrection e P he g hg hs Λ h⟫_ℂ)
      atTop (𝓝 ⟪f,Cutoff.Inverse.singularSchurCorrection e P he g hg hs h⟫_ℂ) := by
  let L : (Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P) →L[ℂ] ℂ :=
    (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ (Energy.OneParticleSpace P) h)
  exact (L.continuous.tendsto (Cutoff.Inverse.singularSchurCorrection e P he g hg hs)).comp
    (Cutoff.Inverse.schurCorrection_tendsto e P he g hg hs)

end WeakCoupling.Kernel.Construction
