module

public import WeakCoupling.Fock.Annihilation.Bounds

/-!
# Weighted annihilation fields in Bochner L²

The energy-weighted annihilation representatives are square integrable on each product
configuration space. Their sector norms are summable, so they assemble into a Bochner L²
field with an explicit norm identity.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

theorem movingEnergyWeight_measurable (P : Fock.Momentum) (n : ℕ) :
    Measurable (fun p : Fock.Momentum × Fock.Configuration n => Froehlich.Fiber.energyWeight (P-p.1) n p.2) := by
  unfold Froehlich.Fiber.energyWeight Froehlich.Fiber.freeSymbol
  exact (measurable_const.add
    (((((Fock.sectorMomentum_measurable n).comp measurable_snd).sub
      (measurable_const.sub measurable_fst)).norm.pow_const (2 : ℕ)).add measurable_const)).sqrt

theorem movingEnergySection_memLp (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    MemLp (movingEnergySection P n (Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1)))) 2
      ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) := by
  let u := Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1))
  let v := Energy.physicalSector (n+1) (Energy.freeActionOnGraph P x (n+1))
  let e := (Fock.splitCoordinates n 0).symm
  have hv : MemLp (fun p => v (e p)) 2
      ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
    (Lp.memLp v).comp_measurePreserving (Fock.splitCoordinates_inverse_preserving n 0)
  have hu := (Lp.memLp u).comp_measurePreserving
    (Fock.splitCoordinates_inverse_preserving n 0)
  have hm : AEStronglyMeasurable (movingEnergySection P n u)
      ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
    (((Complex.continuous_ofReal.measurable.comp (movingEnergyWeight_measurable P n)).aestronglyMeasurable.const_mul (Real.sqrt (n+1 : ℕ) : ℂ)).mul hu.aestronglyMeasurable)
  apply hv.of_le hm
  have hgraph := (Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae
    (Energy.freeActionOnGraph_ae P x (n+1))
  filter_upwards [hgraph] with p hp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [movingEnergySection_norm_sq]
  change (n+1 : ℝ) * Froehlich.Fiber.freeSymbol P (n+1) (e p) * ‖u (e p)‖ ^ 2 ≤ ‖v (e p)‖ ^ 2
  have he : (Froehlich.Fiber.freeSymbol P (n+1) (e p) : ℂ) * u (e p) = v (e p) := by
    simpa only [smul_eq_mul] using hp
  rw [← he, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Froehlich.Fiber.freeSymbol_nonneg P (n+1) (e p))]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [movingEnergyWeight_exact] using movingEnergyWeight_numerical P p.1 n p.2)
    (sq_nonneg _)

def movingProductClass (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
  (movingEnergySection_memLp P x n).toLp _

theorem movingProductClass_ae (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    movingProductClass P x n =ᵐ[(volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)]
      movingEnergySection P n (Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1))) :=
  MemLp.coeFn_toLp _

/-- A strongly measurable Bochner L² class of weighted output sectors. -/
def movingAmbientSectorField (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    Lp (Fock.AmbientSector n) 2 (volume : Measure Fock.Momentum) :=
  (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).symm
    (movingProductClass P x n)

theorem movingAmbientSectorField_norm_sq (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    ‖movingAmbientSectorField P x n‖ ^ 2 =
      ∫ K : Fock.Configuration (n+1), (n+1 : ℝ) * Froehlich.Fiber.freeSymbol P (n+1) K *
        ‖Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1)) K‖ ^ 2 := by
  rw [movingAmbientSectorField, LinearIsometryEquiv.norm_map, MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ p : Fock.Momentum × Fock.Configuration n,
        (n+1 : ℝ) * Froehlich.Fiber.freeSymbol P (n+1) ((Fock.splitCoordinates n 0).symm p) *
          ‖Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1))
            ((Fock.splitCoordinates n 0).symm p)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [movingProductClass_ae P x n] with p hp
      rw [hp, movingEnergySection_norm_sq]
    _ = _ := (Fock.splitCoordinates_inverse_preserving n 0).integral_comp'
      (fun K : Fock.Configuration (n+1) => (n+1 : ℝ) * Froehlich.Fiber.freeSymbol P (n+1) K *
        ‖Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1)) K‖ ^ 2)

theorem movingAmbientSectorField_norm_le (P : Fock.Momentum) (x : Energy.GraphSpace P) (n : ℕ) :
    ‖movingAmbientSectorField P x n‖ ≤ ‖Energy.freeActionOnGraph P x (n+1)‖ := by
  rw [movingAmbientSectorField, LinearIsometryEquiv.norm_map,
    ← (Energy.physicalSector (n+1)).norm_map (Energy.freeActionOnGraph P x (n+1)),
    ← (Fock.splitUnitary n 0).norm_map]
  apply Lp.norm_le_norm_of_ae_le
  have hgraph := (Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae
    (Energy.freeActionOnGraph_ae P x (n+1))
  filter_upwards [movingProductClass_ae P x n,
    Fock.splitUnitary_ae n 0 (Energy.physicalSector (n+1) (Energy.freeActionOnGraph P x (n+1))),
    hgraph] with p hp hv hg
  rw [hp, hv]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [movingEnergySection_norm_sq, ← hg, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Froehlich.Fiber.freeSymbol_nonneg P (n+1) _)]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [movingEnergyWeight_exact] using movingEnergyWeight_numerical P p.1 n p.2)
    (sq_nonneg _)

theorem movingAmbientSectorFields_summable (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Summable (fun n => ‖movingAmbientSectorField P x n‖ ^ 2) := by
  have hv : Summable (fun n => ‖Energy.freeActionOnGraph P x (n+1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr
      ((Analysis.memℓp_two_iff_sq _).mp (Energy.freeActionOnGraph P x).property)
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (movingAmbientSectorField_norm_le P x n)) hv

def movingAmbientSectorSum (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Fock.BochnerSectorSum (volume : Measure Fock.Momentum) (fun n => Fock.AmbientSector n) :=
  ⟨fun n => movingAmbientSectorField P x n,
    (Analysis.memℓp_two_iff_sq _).mpr (movingAmbientSectorFields_summable P x)⟩

/-- Ambient-sector reconstruction is a Bochner class; symmetry and
physical reciprocal-weight identification are proved on this class next. -/
def movingAmbientField (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Fock.BochnerFock (volume : Measure Fock.Momentum) (fun n => Fock.AmbientSector n) :=
  Fock.bochnerUnitary (volume : Measure Fock.Momentum) (fun n => Fock.AmbientSector n)
    (movingAmbientSectorSum P x)

theorem movingAmbientField_norm_sq (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ‖movingAmbientField P x‖ ^ 2 =
      ∑' n : ℕ, ∫ K : Fock.Configuration (n+1), (n+1 : ℝ) * Froehlich.Fiber.freeSymbol P (n+1) K *
        ‖Energy.physicalSector (n+1) (Energy.graphEmbedding P x (n+1)) K‖ ^ 2 := by
  rw [movingAmbientField, LinearIsometryEquiv.norm_map, Analysis.lp_norm_sq]
  exact tsum_congr (movingAmbientSectorField_norm_sq P x)

end WeakCoupling.Fock.Annihilation
