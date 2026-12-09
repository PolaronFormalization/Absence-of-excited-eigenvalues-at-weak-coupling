module

public import WeakCoupling.GroundSource.Identity.Limit
public import WeakCoupling.Kernel.Construction.FormCorrectionGround

/-!
# The singular one-particle source identity

The singular one-particle source satisfies an identity in the complete conjugate dual.
The two sides are obtained as norm limits of the corresponding cutoff loads.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.GroundSource.Identity

def SourceIdentity (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8) : Prop :=
  leftLoad e he g hg hs = rightLoad e he g hg hs ∧
  innerSLFlip ℂ ((1-(((1+e : ℝ) : ℂ) • Feshbach.massOperator 0)-
    Feshbach.correction g e 0 0 hquarter heLower he.2 (by norm_num) hquadratic)
      (GroundSource.oneEnergy e he g hg hs)) = rightLoad e he g hg hs ∧
  ∀ w : Energy.OneParticleSpace 0,
    Integrable (fun k : Fock.Momentum => ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) volume ∧
    Integrable (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
      (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ))) volume ∧
    (∫ k : Fock.Momentum, ((‖k‖^2-e : ℝ) : ℂ)*
      (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*Energy.oneParticleEmbedding 0 (GroundSource.oneEnergy e he g hg hs) k) -
      ⟪w,Feshbach.correction g e 0 0 hquarter heLower he.2 (by norm_num) hquadratic
        (GroundSource.oneEnergy e he g hg hs)⟫_ℂ =
      ∫ k, (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ))

/-- Exact convergence scopes used in the proof: the left side converges
on the full cutoff filter, while the weighted-right DCT is invoked along
the explicit cofinal natural cutoffs, sufficient for uniqueness of limits. -/
def NormConvergence (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  Tendsto (GroundSource.cutoffOneEnergy e he g hg hs) atTop (𝓝 (GroundSource.oneEnergy e he g hg hs)) ∧
  Tendsto (fun Λ : Analysis.PositiveCutoff => innerSLFlip ℂ (cutoffLeftEnergy e he g hg hs Λ))
    atTop (𝓝 (leftLoad e he g hg hs)) ∧
  Tendsto (fun n : ℕ => cutoffWeightedRightLoad e he g hg hs (Analysis.positiveNatCutoff n))
    atTop (𝓝 (rightLoad e he g hg hs)) ∧
  ∀ Λ : Analysis.PositiveCutoff,
    innerSLFlip ℂ (cutoffLeftEnergy e he g hg hs Λ) = cutoffWeightedRightLoad e he g hg hs Λ

theorem source_identity_uniform (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8) :
    SourceIdentity e he g hg hs hquarter heLower hquadratic ∧ NormConvergence e he g hg hs := by
  constructor
  · exact ⟨source_dual_identity e he g hg hs,
      threshold_source_dual_identity e he g hg hs hquarter heLower hquadratic,
      threshold_source_pairing e he g hg hs hquarter heLower hquadratic⟩
  · exact ⟨cutoff_one_energy_tendsto e he g hg hs,cutoff_left_load_tendsto e he g hg hs,
      weighted_right_load_tendsto_sequence e he g hg hs,cutoff_weighted_dual_identity e he g hg hs⟩

theorem source_identity : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2,
    ∃ hquarter : |g| ≤ 1/4,
    ∃ heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g 0),
    ∃ hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8,
      SourceIdentity (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hquarter heLower hquadratic ∧
      NormConvergence (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨s,hs,hSmall⟩ := Kernel.Construction.ground_reference_smallness
  refine ⟨s,hs,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,haux,hquarter,heLower,hquadratic⟩ := hSmall g hgSmall
  exact ⟨he,hg,haux,hquarter,heLower,hquadratic,
    source_identity_uniform _ he g hg haux hquarter heLower hquadratic⟩

end WeakCoupling.GroundSource.Identity
