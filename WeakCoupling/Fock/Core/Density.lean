module

public import WeakCoupling.Fock.Core.Basic

/-!
# Density of the bounded-momentum core

Increasing momentum and particle cutoffs converge strongly to the identity. This proves
density of the bounded-momentum core in Fock space and density of its lift in the number
form space.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace WeakCoupling.Fock.Core

theorem configurationBall_exhausts (n : ℕ) (k : Fock.Configuration n) :
    ∀ᶠ R : ℕ in atTop, k ∈ configurationBall n (R : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (∑ i : Fin n, ‖k i‖))] with R hR
  intro i
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ i)).trans hR

def unweightedSectorCoordinates (n : ℕ) :=
  MathPhys.WeightedL2.coordinates (H := ℂ)
    (w := fun _ : Fock.Configuration n => (1 : ℝ)) (μ := Fock.sectorMeasure n)

theorem physicalSector_momentumCutoff (R : ℝ) (n : ℕ) (u : Fock.Sector n) :
    Energy.physicalSector n (sectorCutoff R n u) =
      unweightedSectorCoordinates n
        (Analysis.WeightedL2.cutoff (w := fun _ : Fock.Configuration n => (1 : ℝ))
          (configurationBall n R) (configurationBall_measurable n R)
          ((unweightedSectorCoordinates n).symm (Energy.physicalSector n u))) := by
  apply Lp.ext
  filter_upwards [sectorCutoff_ae R n u,
    Analysis.WeightedL2.cutoff_ae (w := fun _ : Fock.Configuration n => (1 : ℝ))
      (configurationBall n R) (configurationBall_measurable n R)
      ((unweightedSectorCoordinates n).symm (Energy.physicalSector n u))] with k hk hc
  change (configurationBall n R).indicator (Energy.physicalSector n u : _ → ℂ) k = _ at hc
  rw [← hk]
  calc
    _ = (configurationBall n R).indicator (Energy.physicalSector n u : _ → ℂ) k := by
      by_cases hm : k ∈ configurationBall n R <;> simp [configurationIndicator, hm]
    _ = _ := hc

theorem sectorCutoff_tendsto (n : ℕ) (u : Fock.Sector n) :
    Tendsto (fun R : ℕ => sectorCutoff (R : ℝ) n u) atTop (𝓝 u) := by
  apply (Energy.physicalSector n).isometry.tendsto_nhds_iff.mpr
  have ht := Analysis.WeightedL2.cutoff_tendsto
    (w := fun _ : Fock.Configuration n => (1 : ℝ))
    (fun R : ℕ => configurationBall n (R : ℝ))
    (fun R => configurationBall_measurable n (R : ℝ))
    (Eventually.of_forall (configurationBall_exhausts n))
    ((unweightedSectorCoordinates n).symm (Energy.physicalSector n u))
  have hc := (unweightedSectorCoordinates n).continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, ← physicalSector_momentumCutoff,
    LinearIsometryEquiv.apply_symm_apply] using hc

def sectorApproximation (R n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  if n ≤ R then sectorCutoff (R : ℝ) n else 0

theorem sectorApproximation_norm (R n : ℕ) : ‖sectorApproximation R n‖ ≤ 1 := by
  unfold sectorApproximation
  split_ifs
  · exact sectorCutoff_norm _ _
  · simp

theorem sectorApproximation_tendsto (n : ℕ) (u : Fock.Sector n) :
    Tendsto (fun R => sectorApproximation R n u) atTop (𝓝 u) := by
  apply (sectorCutoff_tendsto n u).congr'
  filter_upwards [eventually_ge_atTop n] with R hR
  simp only [sectorApproximation, ite_eq_left hR]

theorem projection_tendsto (u : Fock.Space) :
    Tendsto (fun R => projection R R u) atTop (𝓝 u) := by
  have ht := Analysis.diagonalMap_tendsto sectorApproximation sectorApproximation_norm
    sectorApproximation_tendsto u
  have he (R : ℕ) : lp.diagonalMap (sectorApproximation R) zero_le_one
      (sectorApproximation_norm R) u = projection R R u := by
    apply lp.ext
    funext n
    change sectorApproximation R n (u n) = _
    rw [projection_apply]
    unfold sectorApproximation
    split_ifs <;> rfl
  simpa only [he] using ht

theorem domain_dense : Dense (domain : Set Fock.Space) := by
  intro u
  apply mem_closure_of_tendsto (projection_tendsto u)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  exact ⟨R,R,hR,hR,projection_idempotent R R u⟩

theorem numberFormEmbedding_boundedMomentumProjection (M R : ℕ) (x : Fock.NumberFormSpace) :
    Fock.numberFormEmbedding (show Fock.NumberFormSpace from projection M R x) =
      projection M R (Fock.numberFormEmbedding x) := by
  apply lp.ext
  funext n
  rw [Fock.numberFormEmbedding_apply]
  change (↑(((n : ℝ)+1)^(-(1/2 : ℝ))) : ℂ) •
    (projection M R (show Fock.Space from x)) n =
      projection M R (Fock.numberFormEmbedding x) n
  rw [projection_apply, projection_apply, Fock.numberFormEmbedding_apply]
  by_cases hn : n ≤ M
  · simp only [ite_eq_left hn, map_smul]
  · simp only [ite_eq_right hn, smul_zero]

theorem numberLift_denseRange : DenseRange numberLift := by
  intro x
  let v : ℕ → Fock.NumberFormSpace := fun R => projection R R x
  have ht : Tendsto v atTop (𝓝 x) := projection_tendsto x
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  have hu : Fock.numberFormEmbedding (v R) ∈ domain := by
    rw [numberFormEmbedding_boundedMomentumProjection]
    exact ⟨R,R,hR,hR,projection_idempotent R R (Fock.numberFormEmbedding x)⟩
  refine ⟨⟨Fock.numberFormEmbedding (v R),hu⟩,?_⟩
  apply Fock.numberFormEmbedding_injective
  exact numberLift_embedding _

end WeakCoupling.Fock.Core
