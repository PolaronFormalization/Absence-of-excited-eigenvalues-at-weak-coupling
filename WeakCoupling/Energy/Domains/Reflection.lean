module

public import WeakCoupling.Energy.Domains.WeightedSymmetries
public import WeakCoupling.Analysis.Measure.Affine

/-!
# Momentum reflection on symmetric sectors

Negating every momentum coordinate preserves the configuration measure and particle
symmetry. The induced sector reflection is an isometric involution with an explicit
almost-everywhere action.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

def configurationNegation (n : ℕ) : Fock.Configuration n ≃ᵐ Fock.Configuration n where
  toFun k i := -k i
  invFun k i := -k i
  left_inv k := by funext i; exact neg_neg _
  right_inv k := by funext i; exact neg_neg _
  measurable_toFun := Measurable.of_eval (fun i => (measurable_pi_apply i).neg)
  measurable_invFun := Measurable.of_eval (fun i => (measurable_pi_apply i).neg)

theorem configurationNegation_preserving (n : ℕ) :
    MeasurePreserving (configurationNegation n) (Fock.sectorMeasure n) (Fock.sectorMeasure n) :=
  measurePreserving_pi (fun _ : Fin n => (volume : Measure Fock.Momentum))
    (fun _ : Fin n => (volume : Measure Fock.Momentum)) (fun _ => Analysis.Measure.space_negation_preserving)

def ambientReflection (n : ℕ) : Fock.AmbientSector n ≃ₗᵢ[ℂ] Fock.AmbientSector n :=
  Fock.pullbackUnitary (configurationNegation n) (configurationNegation_preserving n)

theorem ambientReflection_ae (n : ℕ) (u : Fock.AmbientSector n) :
    ambientReflection n u =ᵐ[Fock.sectorMeasure n] (fun k => u (fun i => -k i)) :=
  Fock.pullbackUnitary_ae (configurationNegation n) (configurationNegation_preserving n) u

theorem ambientReflection_involutive (n : ℕ) : Function.Involutive (ambientReflection n) := by
  intro u
  apply Lp.ext
  filter_upwards [ambientReflection_ae n (ambientReflection n u),
    (configurationNegation_preserving n).quasiMeasurePreserving.ae (ambientReflection_ae n u)] with k hk hu
  rw [hk]
  change ambientReflection n u (fun i => -k i) = u (fun i => -(-k i)) at hu
  simpa only [neg_neg] using hu

theorem ambientReflection_symmetric (n : ℕ) (u : Fock.AmbientSector n)
    (hu : u ∈ Fock.symmetricSector n) : ambientReflection n u ∈ Fock.symmetricSector n := by
  apply (Fock.symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (configurationNegation_preserving n).quasiMeasurePreserving.ae
    ((Fock.symmetricSector_mem_iff n u).mp hu τ)
  have ha := ambientReflection_ae n u
  filter_upwards [ha, (Fock.permute_preserving n τ).quasiMeasurePreserving.ae ha,
    hs] with k hk ht hs
  simp only [Fock.permute_eq] at ht
  rw [ht, hk]
  exact hs

def sectorReflection (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  (Fock.Currying.symmetricProjection n).comp ((ambientReflection n).toLinearIsometry.toContinuousLinearMap.comp
    (Energy.physicalSector n).toContinuousLinearMap)

theorem sectorReflection_physical (n : ℕ) (u : Fock.Sector n) :
    Energy.physicalSector n (sectorReflection n u) = ambientReflection n (Energy.physicalSector n u) := by
  have hi (v : Fock.Sector n) :
      Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n v) = Energy.physicalSector n v := by
    cases n <;> rfl
  have hu : Energy.physicalSector n u ∈ Fock.symmetricSector n := by
    rw [← hi u]
    exact (Fock.scalarSmearingKernelFixed_iff n _).mp (Fock.ordinarySectorKernel n u).property
  rw [← hi (sectorReflection n u)]
  exact Fock.Currying.kernelRepresentative_sliceProjection n _ ((Fock.scalarSmearingKernelFixed_iff n _).mpr
    (ambientReflection_symmetric n _ hu))

theorem sectorReflection_norm (n : ℕ) (u : Fock.Sector n) :
    ‖sectorReflection n u‖ = ‖u‖ := by
  rw [← (Energy.physicalSector n).norm_map (sectorReflection n u), sectorReflection_physical,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

theorem sectorReflection_involutive (n : ℕ) : Function.Involutive (sectorReflection n) := by
  intro u
  apply (Energy.physicalSector n).injective
  rw [sectorReflection_physical, sectorReflection_physical, ambientReflection_involutive]

end WeakCoupling.Energy.Domains
