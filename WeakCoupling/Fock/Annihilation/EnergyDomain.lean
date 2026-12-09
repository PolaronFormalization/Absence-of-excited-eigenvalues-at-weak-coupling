module

public import WeakCoupling.Fock.Annihilation.Symmetry

/-!
# Annihilation takes values in moving energy domains

The symmetric weighted sectors assemble into a Fock-valued L² field. Inverting the
energy embedding at P-k proves that the annihilation field of a free graph vector
belongs to the moving fiber energy domain almost everywhere.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

def movingSectorField (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum) :=
  Analysis.L2.amplify volume (Fock.Currying.symmetricProjection n) (movingAmbientSectorField P x n)

theorem movingSectorField_ae (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Energy.physicalSector n (movingSectorField P x n k) = movingAmbientSectorField P x n k := by
  filter_upwards [Analysis.L2.amplify_ae volume (Fock.Currying.symmetricProjection n) (movingAmbientSectorField P x n),
    movingAmbientSectorField_symmetric P x] with k hk hs
  rw [show movingSectorField P x n k =
    Fock.Currying.symmetricProjection n (movingAmbientSectorField P x n k) from hk]
  exact symmetric_sliceProjection_physical n _ (hs n)

theorem movingSectorField_norm (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    ‖movingSectorField P x n‖ = ‖movingAmbientSectorField P x n‖ := by
  have hn : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      ‖movingSectorField P x n k‖ = ‖movingAmbientSectorField P x n k‖ :=
    (movingSectorField_ae P x n).mono (fun k hk => by
      rw [← hk, LinearIsometry.norm_map])
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.symm.le)))

def movingSectorSum (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Fock.BochnerSectorSum (volume : Measure Fock.Momentum) Fock.Sector :=
  ⟨fun n => movingSectorField P x n,
    (Analysis.memℓp_two_iff_sq _).mpr (by
      simpa only [movingSectorField_norm] using movingAmbientSectorFields_summable P x)⟩

def movingField (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.bochnerUnitary volume Fock.Sector (movingSectorSum P x)

theorem movingField_physical (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      Energy.physicalSector n (movingField P x k n) = movingAmbientSectorField P x n k := by
  have ha := Fock.bochnerReconstruct_ae (volume : Measure Fock.Momentum) Fock.Sector
    (movingSectorSum P x)
  filter_upwards [ha, ae_all_iff.mpr (movingSectorField_ae P x)] with k hk hs
  intro n
  have he : movingField P x k n = movingSectorField P x n k := hk n
  rw [he]
  exact hs n

theorem movingField_norm_sq (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ‖movingField P x‖ ^ 2 = ‖movingAmbientField P x‖ ^ 2 := by
  rw [movingField, movingAmbientField, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, Analysis.lp_norm_sq, Analysis.lp_norm_sq]
  apply tsum_congr
  intro n
  exact congrArg (fun r : ℝ => r^2) (movingSectorField_norm P x n)

/-- An isolated moving-energy coordinate, obtained from an honest
canonical Fock-valued L² class. -/
def energySlice (P : Fock.Momentum) (x : Energy.GraphSpace P) (k : Fock.Momentum) : EnergySpace (P-k) :=
  (Froehlich.Fiber.energyCoordinates (P-k)).symm (movingField P x k)

theorem energySlice_embedding (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Energy.embedding (P-k) (energySlice P x k) =
        Fock.annihilationField (numberCoordinates P x) k := by
  filter_upwards [movingField_physical P x, movingAmbientSectorField_physical P x]
    with k hc hp
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have he := Energy.sectorEmbedding_weighted_ae (P-k) n (movingField P x k n)
  filter_upwards [he, hp n] with K hK hpK
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (P-k) n K))))
  have hcoordinates : Energy.embedding (P-k) (energySlice P x k) n =
      Energy.sectorEmbedding (P-k) n (movingField P x k n) := by
    rw [Energy.embedding_apply]
    change Energy.sectorEmbedding (P-k) n
      (Froehlich.Fiber.energyCoordinates (P-k) ((Froehlich.Fiber.energyCoordinates (P-k)).symm (movingField P x k)) n) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hcoordinates]
  have hcK := congrArg (fun v : Fock.AmbientSector n => v K) (hc n)
  simpa only [smul_eq_mul] using hK.trans (hcK.trans hpK.symm)

theorem annihilationField_movingEnergy_domain (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (numberCoordinates P x) k ∈ (Energy.weightOperator (P-k)).domain := by
  filter_upwards [energySlice_embedding P x] with k hk
  rw [← hk]
  exact Energy.embedding_mem_domain (P-k) _

end WeakCoupling.Fock.Annihilation
