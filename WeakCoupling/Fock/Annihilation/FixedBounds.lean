module

public import WeakCoupling.Fock.Annihilation.FixedSpace

/-!
# Continuity of the fixed-energy reconstruction

The reconstructed field maps under the energy embedding to the restricted physical
annihilation field. Its Bochner L² norm is bounded by the free operator graph norm with
the explicit weight-comparison constant.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Classical ENNReal
namespace WeakCoupling.Fock.Annihilation

section FixedSet
variable (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
  (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

theorem fixedField_physical (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      Energy.physicalSector n (fixedField P K hK R hR hKR x k n) =
        fixedAmbientSectorField P K hK R hR hKR x n k := by
  have ha := Fock.bochnerReconstruct_ae (volume : Measure Fock.Momentum) Fock.Sector
    (fixedSectorSum P K hK R hR hKR x)
  filter_upwards [ha, ae_all_iff.mpr (fixedSectorField_physical P K hK R hR hKR x)] with k hk hs
  intro n
  have he : fixedField P K hK R hR hKR x k n =
      fixedSectorField P K hK R hR hKR x n k := hk n
  rw [he]
  exact hs n

theorem fixedEnergyField_embedding (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Energy.embedding 0 (fixedEnergyField P K hK R hR hKR x k) =
        K.indicator (Fock.annihilationField (numberCoordinates P x)) k := by
  filter_upwards [fixedField_physical P K hK R hR hKR x,
    fixedAmbientSectorField_physical P K hK R hR hKR x,
    ((Froehlich.Fiber.energyCoordinates 0).symm.toLinearIsometry.toContinuousLinearMap).coeFn_compLp
      (fixedField P K hK R hR hKR x)] with k hc hp he
  have he' : fixedEnergyField P K hK R hR hKR x k =
      (Froehlich.Fiber.energyCoordinates 0).symm (fixedField P K hK R hR hKR x k) := he
  rw [he']
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have hw := Energy.sectorEmbedding_weighted_ae 0 n (fixedField P K hK R hR hKR x k n)
  filter_upwards [hw, hp n] with L hw hpL
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight 0 n L))))
  have hcoordinates : Energy.embedding 0 ((Froehlich.Fiber.energyCoordinates 0).symm
      (fixedField P K hK R hR hKR x k)) n =
      Energy.sectorEmbedding 0 n (fixedField P K hK R hR hKR x k n) := by
    rw [Energy.embedding_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hcoordinates]
  have hcL := congrArg (fun v : Fock.AmbientSector n => v L) (hc n)
  simpa only [smul_eq_mul] using hw.trans (hcL.trans hpL.symm)

theorem fixedField_norm_le (x : Energy.GraphSpace P) :
    ‖fixedField P K hK R hR hKR x‖ ≤
      fixedFieldConstant P R * ‖movingField P x‖ := by
  have hC : 0 ≤ fixedFieldConstant P R := Real.sqrt_nonneg _
  rw [fixedField, movingField, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  have h : ‖fixedSectorSum P K hK R hR hKR x‖ ≤
      ‖(fixedFieldConstant P R : ℂ) • movingSectorSum P x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖fixedSectorField P K hK R hR hKR x n‖ ≤
      ‖(fixedFieldConstant P R : ℂ) • movingSectorField P x n‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC,
      movingSectorField_norm]
    exact fixedSectorField_bound P K hK R hR hKR x n
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] using h

theorem fixedEnergyField_norm (x : Energy.GraphSpace P) :
    ‖fixedEnergyField P K hK R hR hKR x‖ = ‖fixedField P K hK R hR hKR x‖ := by
  have hn : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      ‖fixedEnergyField P K hK R hR hKR x k‖ = ‖fixedField P K hK R hR hKR x k‖ := by
    filter_upwards [((Froehlich.Fiber.energyCoordinates 0).symm.toLinearIsometry.toContinuousLinearMap).coeFn_compLp
      (fixedField P K hK R hR hKR x)] with k hk
    have he : fixedEnergyField P K hK R hR hKR x k =
        (Froehlich.Fiber.energyCoordinates 0).symm (fixedField P K hK R hR hKR x k) := hk
    rw [he, LinearIsometryEquiv.norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.symm.le)))

theorem fixedEnergyField_bound (x : Energy.GraphSpace P) :
    ‖fixedEnergyField P K hK R hR hKR x‖ ≤ fixedFieldConstant P R * ‖x‖ := by
  rw [fixedEnergyField_norm]
  have hfree : ‖Energy.freeActionOnGraph P x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := Energy.graph_norm_identity P x
    nlinarith [sq_nonneg ‖Energy.graphEmbedding P x‖]
  have hmove : ‖movingField P x‖ ≤ ‖Energy.freeActionOnGraph P x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (movingField_sharp_bound P x)
  exact (fixedField_norm_le P K hK R hR hKR x).trans
    (mul_le_mul_of_nonneg_left (hmove.trans hfree) (Real.sqrt_nonneg _))

end FixedSet
end WeakCoupling.Fock.Annihilation
