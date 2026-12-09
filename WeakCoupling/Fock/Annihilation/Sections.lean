module

public import WeakCoupling.Fock.Annihilation.Weighted
public import WeakCoupling.Energy.Domains.FreeForm
public import WeakCoupling.Fock.Core.Fields

/-!
# Physical representatives of the weighted fields

Free graph coordinates give the number form coordinates needed to evaluate the
annihilation field. Product-space sections identify the weighted sector fields with that
physical annihilation field almost everywhere.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

def numberCoordinates (P : Fock.Momentum) : Energy.GraphSpace P →L[ℂ] Fock.NumberFormSpace :=
  (Energy.numberCoordinates P).comp
    ((Energy.embedding P).adjoint.comp ((Energy.freeActionOnGraph P) + Energy.graphEmbedding P))

theorem numberCoordinates_embedding (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Fock.numberFormEmbedding (numberCoordinates P x) = Energy.graphEmbedding P x := by
  change Fock.numberFormEmbedding (Energy.numberCoordinates P
    ((Energy.embedding P).adjoint (Energy.freeActionOnGraph P x + Energy.graphEmbedding P x))) = _
  rw [Energy.numberCoordinates_intertwines]
  apply Energy.Domains.freeOperator_graph_energyLift
  exact (Energy.Domains.freeOperator_graph_ae_iff P _ _).mpr (Energy.freeActionOnGraph_ae P x)

theorem movingAmbientSectorField_sections (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      movingAmbientSectorField P x n k =ᵐ[Fock.sectorMeasure n]
        (fun K => movingEnergySection P n
          (Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1))) (k,K)) := by
  have hs := Fock.Currying.productUnitary_sections volume (Fock.sectorMeasure n)
    (movingAmbientSectorField P x n)
  have hc := Measure.ae_ae_of_ae_prod (movingProductClass_ae P x n)
  have he : Analysis.L2.productUnitary volume (Fock.sectorMeasure n)
      (movingAmbientSectorField P x n) = movingProductClass P x n :=
    (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).apply_symm_apply _
  rw [he] at hs
  filter_upwards [hs, hc] with k hk hc
  exact hk.symm.trans hc

/-- The constructed weighted L² slice is precisely the moving graph weight
times the physical canonical annihilation slice, with no representative
evaluation asserted outside the two almost-everywhere quantifiers. -/
theorem movingAmbientSectorField_physical (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      (fun K => (Froehlich.Fiber.energyWeight (P-k) n K : ℂ) *
        Energy.physicalSector n ((Fock.annihilationField (numberCoordinates P x) k) n) K)
        =ᵐ[Fock.sectorMeasure n] movingAmbientSectorField P x n k := by
  have hf := Fock.annihilationField_representative_common_ae (numberCoordinates P x)
  rw [numberCoordinates_embedding] at hf
  filter_upwards [hf, ae_all_iff.mpr (movingAmbientSectorField_sections P x)] with k hk hs
  intro n
  have hphys := Fock.Core.kernelRepresentative_physical n ((Fock.annihilationField (numberCoordinates P x) k) n)
  have hkn := hk n
  rw [hphys] at hkn
  filter_upwards [hkn, hs n] with K hK hsK
  rw [hK, hsK]
  unfold movingEnergySection
  simp only [smul_eq_mul]
  dsimp only [Energy.physicalSector]
  ring

end WeakCoupling.Fock.Annihilation
