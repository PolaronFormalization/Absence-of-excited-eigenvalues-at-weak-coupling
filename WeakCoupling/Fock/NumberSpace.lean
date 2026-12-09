module

public import WeakCoupling.Fock.Currying.Basic
public import WeakCoupling.Fock.Bochner.Coordinates
public import WeakCoupling.Fock.Kernel.Bounds

/-!
# The annihilation field on the number form domain

The number form space is represented by weighted Fock coordinates with a dense physical
embedding. Sector currying constructs the momentum-dependent annihilation field, proves
its number-energy norm identity, and determines its behavior on the vacuum, one-particle
vectors, and particle cutoffs.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace WeakCoupling.Fock

abbrev NumberFormSpace := Analysis.HilbertSum.NumberPowerCoordinates Fock.Sector (1/2)

def numberFormGraph : Analysis.WeightedGraph Fock.Space NumberFormSpace :=
  Analysis.HilbertSum.numberWeightedGraph Fock.Sector (1/2) (by positivity)

def numberFormEmbedding : NumberFormSpace →L[ℂ] Fock.Space :=
  numberFormGraph.embedding

theorem numberFormEmbedding_apply (x : NumberFormSpace) (n : ℕ) :
    numberFormEmbedding x n =
      (↑(((n : ℝ)+1)^(-(1/2 : ℝ))) : ℂ) • (show Fock.Space from x) n :=
  Analysis.HilbertSum.numberGraphEmbedding_apply Fock.Sector (1/2) (by positivity) x n

theorem numberFormEmbedding_sqrt_apply (x : NumberFormSpace) (n : ℕ) :
    numberFormEmbedding x n =
      (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • (show Fock.Space from x) n := by
  rw [numberFormEmbedding_apply, Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)+1),
    Real.sqrt_eq_rpow]

theorem numberFormEmbedding_injective : Function.Injective numberFormEmbedding :=
  numberFormGraph.embedding_injective

theorem numberFormEmbedding_dense : DenseRange numberFormEmbedding :=
  numberFormGraph.embedding_dense

theorem numberFormEmbedding_opNorm : ‖numberFormEmbedding‖ ≤ 1 :=
  numberFormGraph.embedding_norm_le

theorem numberFormEmbedding_range : Set.range numberFormEmbedding =
    ((Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain : Set Fock.Space) := by
  change Set.range (Analysis.HilbertSum.scalarReciprocal Fock.Sector
    (fun n => ((n : ℝ)+1)^(1/2 : ℝ)) (Analysis.HilbertSum.shiftedNumber_weight_one (1/2) (by positivity))) = _
  rw [Analysis.HilbertSum.scalarReciprocal_range,
    Analysis.HilbertSum.numberPower_domain_eq Fock.Sector (1/2) (by positivity)]
  rfl

def numberFormRootInput (x : NumberFormSpace) :
    (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain :=
  ⟨numberFormEmbedding x, numberFormEmbedding_range.subset ⟨x, rfl⟩⟩

theorem numberFormEmbedding_weighted_norm (x : NumberFormSpace) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ((n : ℝ)+1) * ‖numberFormEmbedding x n‖ ^ 2 := by
  have he : lp.diagonal Fock.Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))
      ⟨numberFormEmbedding x, numberFormGraph.embedding_mem x⟩ = (show Fock.Space from x) :=
    numberFormGraph.product_embedding x
  have h := lp.diagonal_norm_sq Fock.Sector
    (fun n => ((n : ℝ)+1)^(1/2 : ℝ)) ⟨numberFormEmbedding x, numberFormGraph.embedding_mem x⟩
  rw [he] at h
  simp_rw [Analysis.HilbertSum.rpow_square _ _ (by positivity : 0 ≤ (Nat.cast _ : ℝ)+1)] at h
  norm_num at h
  exact h

theorem numberFormRoot_norm (x : NumberFormSpace) :
    ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput x)‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) * ‖numberFormEmbedding x n‖ ^ 2 := by
  have h := Analysis.HilbertSum.numberPower_norm_sq Fock.Sector (1/2)
    (by norm_num : (1/2 : ℝ) ≠ 0) (numberFormRootInput x)
  simp_rw [Analysis.HilbertSum.rpow_square _ _ (Nat.cast_nonneg _)] at h
  norm_num at h
  exact h

theorem numberFormRoot_summable (x : NumberFormSpace) :
    Summable (fun n : ℕ => (n : ℝ) * ‖numberFormEmbedding x n‖ ^ 2) := by
  have h := (Analysis.HilbertSum.numberPower_domain Fock.Sector (1/2)
    (by positivity) (numberFormEmbedding x)).mp (numberFormRootInput x).property
  norm_num at h
  exact h

theorem numberForm_norm_identity (x : NumberFormSpace) :
    ‖x‖ ^ 2 = ‖numberFormEmbedding x‖ ^ 2 +
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput x)‖ ^ 2 := by
  have hu := (Analysis.memℓp_two_iff_sq _).mp (numberFormEmbedding x).property
  rw [numberFormEmbedding_weighted_norm, numberFormRoot_norm, Fock.norm_sq_eq_tsum]
  have he : (fun n : ℕ => ((n : ℝ)+1) * ‖numberFormEmbedding x n‖ ^ 2) =
      (fun n : ℕ => ‖numberFormEmbedding x n‖ ^ 2 + (n : ℝ) * ‖numberFormEmbedding x n‖ ^ 2) := by
    funext n
    ring
  rw [he]
  exact Summable.tsum_add hu (numberFormRoot_summable x)

/-- One output sector of the momentum-indexed annihilation field, on number coordinates. -/
def annihilationSector (n : ℕ) : NumberFormSpace →L[ℂ]
    Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum) :=
  (Real.sqrt (n+1 : ℕ) : ℂ) • (Currying.curry n).comp
    ((lp.evalCLM ℂ Fock.Sector 2 (n+1)).comp numberFormEmbedding)

theorem annihilationSector_norm_sq (n : ℕ) (x : NumberFormSpace) :
    ‖annihilationSector n x‖ ^ 2 =
      ((n+1 : ℕ) : ℝ) * ‖numberFormEmbedding x (n+1)‖ ^ 2 := by
  change ‖(Real.sqrt (n+1 : ℕ) : ℂ) • Currying.curry n (numberFormEmbedding x (n+1))‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg (n+1)), Currying.curry_norm]

theorem annihilationSectors_mem (x : NumberFormSpace) :
    Memℓp (fun n => annihilationSector n x) 2 := by
  apply (Analysis.memℓp_two_iff_sq _).mpr
  simp_rw [annihilationSector_norm_sq]
  exact (summable_nat_add_iff 1).mpr (numberFormRoot_summable x)

def annihilationSectorsLinear : NumberFormSpace →ₗ[ℂ]
    BochnerSectorSum (volume : Measure Fock.Momentum) Fock.Sector where
  toFun x := ⟨fun n => annihilationSector n x, annihilationSectors_mem x⟩
  map_add' x y := by
    apply lp.ext
    funext n
    exact (annihilationSector n).map_add x y
  map_smul' c x := by
    apply lp.ext
    funext n
    exact (annihilationSector n).map_smul c x

theorem annihilationSectors_norm_sq (x : NumberFormSpace) :
    ‖annihilationSectorsLinear x‖ ^ 2 =
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput x)‖ ^ 2 := by
  rw [Analysis.lp_norm_sq, numberFormRoot_norm]
  change (∑' n : ℕ, ‖annihilationSector n x‖ ^ 2) = _
  simp_rw [annihilationSector_norm_sq]
  have h := (numberFormRoot_summable x).tsum_eq_zero_add
  simpa only [Nat.cast_zero, zero_mul, zero_add] using h.symm

def annihilationFieldLinear : NumberFormSpace →ₗ[ℂ]
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  (bochnerUnitary volume Fock.Sector).toLinearMap.comp annihilationSectorsLinear

theorem annihilationFieldLinear_norm_sq (x : NumberFormSpace) :
    ‖annihilationFieldLinear x‖ ^ 2 =
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput x)‖ ^ 2 := by
  change ‖bochnerUnitary volume Fock.Sector (annihilationSectorsLinear x)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  exact annihilationSectors_norm_sq x

theorem annihilationFieldLinear_bound (x : NumberFormSpace) :
    ‖annihilationFieldLinear x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [annihilationFieldLinear_norm_sq]
  have h := numberForm_norm_identity x
  nlinarith [sq_nonneg ‖numberFormEmbedding x‖]

/-- The specified field on the complete number-form carrier, not an operator at a fixed k. -/
def annihilationField : NumberFormSpace →L[ℂ]
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  annihilationFieldLinear.mkContinuous 1
    (fun x => by simpa only [one_mul] using annihilationFieldLinear_bound x)

theorem annihilationField_norm_sq (x : NumberFormSpace) :
    ‖annihilationField x‖ ^ 2 =
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput x)‖ ^ 2 :=
  annihilationFieldLinear_norm_sq x

theorem annihilationField_opNorm : ‖annihilationField‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖annihilationFieldLinear x‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using annihilationFieldLinear_bound x

theorem annihilationField_component (x : NumberFormSpace) (n : ℕ) :
    bochnerCoordinate volume Fock.Sector n (annihilationField x) = annihilationSector n x :=
  bochnerCoordinate_unitary volume Fock.Sector (annihilationSectorsLinear x) n

theorem annihilationField_common_ae (x : NumberFormSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n, (annihilationField x k) n = annihilationSector n x k :=
  bochnerReconstruct_ae volume Fock.Sector (annihilationSectorsLinear x)

theorem annihilationField_scaled_common_ae (x : NumberFormSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      (annihilationField x k) n = (Real.sqrt (n+1 : ℕ) : ℂ) •
        Currying.curry n (numberFormEmbedding x (n+1)) k := by
  have hs (n : ℕ) : ∀ᵐ k ∂(volume : Measure Fock.Momentum), annihilationSector n x k =
      (Real.sqrt (n+1 : ℕ) : ℂ) • Currying.curry n (numberFormEmbedding x (n+1)) k :=
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ) (Currying.curry n (numberFormEmbedding x (n+1)))
  filter_upwards [annihilationField_common_ae x, ae_all_iff.mpr hs] with k hk hs₀
  exact fun n => (hk n).trans (hs₀ n)

theorem annihilationField_representative_common_ae (x : NumberFormSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      (kernelFixedInclusion n
        (ordinarySectorKernel n ((annihilationField x k) n)) : Fock.AmbientSector n) =ᵐ[Fock.sectorMeasure n]
          (fun K => (Real.sqrt (n+1 : ℕ) : ℂ) •
            sectorInclusion n (numberFormEmbedding x (n+1))
              ((Fock.splitCoordinates n 0).symm (k,K))) := by
  have hs (n : ℕ) := Currying.curry_sections n (numberFormEmbedding x (n+1))
  filter_upwards [annihilationField_scaled_common_ae x, ae_all_iff.mpr hs] with k hk hs₀
  intro n
  rw [hk n, map_smul, map_smul]
  exact (Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ)
    (kernelFixedInclusion n (ordinarySectorKernel n
      (Currying.curry n (numberFormEmbedding x (n+1)) k)))).trans
        ((hs₀ n).mono (fun K hK => congrArg ((Real.sqrt (n+1 : ℕ) : ℂ) • ·) hK))

theorem sectorCurrying_oneParticle (f : Fock.OneParticleSpace) :
    Currying.curry 0 (oneParticleCoordinate f) = f := by
  apply Lp.ext
  have hi : (sectorInclusion 0 (oneParticleCoordinate f) : Fock.Configuration 1 → ℂ) =ᵐ[Fock.sectorMeasure 1]
      (fun K => f (K 0)) := by
    rw [oneParticleCoordinate_representative]
    exact Lp.coeFn_compMeasurePreserving f oneBosonCoordinate_preserving
  have ht := Measure.ae_ae_of_ae_prod
    ((splitCoordinates_inverse_preserving 0 0).quasiMeasurePreserving.ae hi)
  filter_upwards [Currying.curry_sections 0 (oneParticleCoordinate f), ht] with k hk ht₀
  let a : ℂ := Currying.curry 0 (oneParticleCoordinate f) k
  have he : ∀ᵐ K ∂Fock.sectorMeasure 0, a = f k := by
    filter_upwards [hk, ht₀, Fock.vacuumEmbedding_ae a] with K h₁ h₂ h₃
    have hz := congrArg (fun t : Fock.AmbientSector 0 => t K) (Currying.kernelRepresentative_zero a)
    exact h₃.symm.trans (hz.symm.trans (h₁.trans (h₂.trans
      (congrArg f (insertCoordinate_same 0 0 k K)))))
  obtain ⟨K, hK⟩ := he.exists
  exact hK

/-- Physical one-particle input, with its proved shifted-number domain witness. -/
def numberOneParticleInput (f : Fock.OneParticleSpace) : numberFormGraph.domain :=
  ⟨oneParticleInclusion f,
    Analysis.HilbertSum.scalarDiagonal_single_mem Fock.Sector
      (fun n => ((n : ℝ)+1)^(1/2 : ℝ)) 1 (oneParticleCoordinate f)⟩

/-- Coordinates of the physical vector `oneParticleInclusion f`; its coordinate-one
weight is √2, so this is not the underlying unweighted inclusion. -/
def numberOneParticleLift (f : Fock.OneParticleSpace) : NumberFormSpace :=
  numberFormGraph.product (numberOneParticleInput f)

theorem numberFormEmbedding_oneParticleLift (f : Fock.OneParticleSpace) :
    numberFormEmbedding (numberOneParticleLift f) = oneParticleInclusion f :=
  numberFormGraph.embedding_product (numberOneParticleInput f)

/-- Explicit type bridge for the existing scalar vacuum sector in Bochner L². -/
def zeroSectorField (f : Fock.OneParticleSpace) : Lp (Fock.Sector 0) 2 (volume : Measure Fock.Momentum) := f

theorem annihilationSectors_oneParticle (f : Fock.OneParticleSpace) :
    annihilationSectorsLinear (numberOneParticleLift f) =
      lp.single (E := fun n => Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum)) 2 0 (zeroSectorField f) := by
  apply lp.ext
  funext n
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
    Currying.curry n (numberFormEmbedding (numberOneParticleLift f) (n+1)) =
      (lp.single (E := fun n => Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum)) 2 0 (zeroSectorField f)) n
  rw [numberFormEmbedding_oneParticleLift, oneParticleInclusion_apply]
  by_cases hn : n = 0
  · subst n
    rw [lp.single_apply_self, lp.single_apply_self]
    simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul]
    change Currying.curry 0 (oneParticleCoordinate f) =
      (show Lp (Fock.Sector 0) 2 (volume : Measure Fock.Momentum) from f)
    exact sectorCurrying_oneParticle f
  · rw [lp.single_apply_ne _ _ _ (show n+1 ≠ 1 by omega), map_zero, smul_zero,
      lp.single_apply_ne _ _ _ hn]

theorem annihilationField_oneParticle (f : Fock.OneParticleSpace) :
    annihilationField (numberOneParticleLift f) =
      (lp.singleContinuousLinearMap ℂ Fock.Sector 2 0).compLp (zeroSectorField f) := by
  change bochnerUnitary volume Fock.Sector
    (annihilationSectorsLinear (numberOneParticleLift f)) = _
  rw [annihilationSectors_oneParticle]
  exact bochnerUnitary_single volume Fock.Sector 0 (zeroSectorField f)

theorem annihilationField_oneParticle_ae (f : Fock.OneParticleSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      annihilationField (numberOneParticleLift f) k = f k • Fock.vacuum := by
  rw [annihilationField_oneParticle]
  filter_upwards [(lp.singleContinuousLinearMap ℂ Fock.Sector 2 0).coeFn_compLp (zeroSectorField f)] with k hk
  rw [hk]
  change lp.single (E := Fock.Sector) 2 0 (show Fock.Sector 0 from f k) =
    f k • lp.single (E := Fock.Sector) 2 0 (show Fock.Sector 0 from (1 : ℂ))
  rw [← lp.single_smul]
  congr 1
  change f k = f k * (1 : ℂ)
  exact (mul_one _).symm

def numberVacuumLift : NumberFormSpace :=
  Analysis.HilbertSum.numberGraphCopy Fock.Sector (1/2) Fock.vacuum

theorem numberFormEmbedding_vacuum : numberFormEmbedding numberVacuumLift = Fock.vacuum := by
  apply lp.ext
  funext n
  rw [numberFormEmbedding_apply]
  change (↑(((n : ℝ)+1)^(-(1/2 : ℝ))) : ℂ) • Fock.vacuum n = Fock.vacuum n
  cases n with
  | zero =>
    simp only [Fock.vacuum_zero, Nat.cast_zero, zero_add, Real.one_rpow, Complex.ofReal_one]
    change (1 : ℂ) * (1 : ℂ) = 1
    exact one_mul 1
  | succ n => simp [Fock.vacuum_succ]

theorem annihilationField_of_vacuum (x : NumberFormSpace)
    (hx : numberFormEmbedding x = Fock.vacuum) : annihilationField x = 0 := by
  apply bochnerCoordinate_ext volume Fock.Sector
  intro n
  rw [annihilationField_component, map_zero]
  change (Real.sqrt (n+1 : ℕ) : ℂ) • Currying.curry n (numberFormEmbedding x (n+1)) = 0
  rw [hx, Fock.vacuum_succ, map_zero, smul_zero]

theorem annihilationField_vacuum : annihilationField numberVacuumLift = 0 :=
  annihilationField_of_vacuum numberVacuumLift numberFormEmbedding_vacuum

/-- Particle selection on number coordinates uses exactly the coordinate selection. -/
def numberFormCutoff (m : ℕ) : NumberFormSpace →L[ℂ] NumberFormSpace := by
  change Fock.Space →L[ℂ] Fock.Space
  exact Fock.cutoff m

def numberFormHighProjection (m : ℕ) : NumberFormSpace →L[ℂ] NumberFormSpace := by
  change Fock.Space →L[ℂ] Fock.Space
  exact highSectorProjection m

theorem numberFormEmbedding_cutoff (m : ℕ) (x : NumberFormSpace) :
    numberFormEmbedding (numberFormCutoff m x) = Fock.cutoff m (numberFormEmbedding x) := by
  apply lp.ext
  funext n
  rw [numberFormEmbedding_apply]
  change (↑(((n : ℝ)+1)^(-(1/2 : ℝ))) : ℂ) •
    lp.truncation Fock.Sector m (show Fock.Space from x) n =
      lp.truncation Fock.Sector m (numberFormEmbedding x) n
  rw [lp.truncation_apply, lp.truncation_apply]
  by_cases hn : n ≤ m
  · simp only [ite_eq_left hn]
    exact (numberFormEmbedding_apply x n).symm
  · simp only [ite_eq_right hn, smul_zero]

theorem numberFormEmbedding_highProjection (m : ℕ) (x : NumberFormSpace) :
    numberFormEmbedding (numberFormHighProjection m x) =
      highSectorProjection m (numberFormEmbedding x) := by
  cases m with
  | zero => rfl
  | succ m =>
    change numberFormEmbedding (x - numberFormCutoff m x) =
      numberFormEmbedding x - Fock.cutoff m (numberFormEmbedding x)
    rw [map_sub, numberFormEmbedding_cutoff]

theorem annihilationSectors_cutoff (m : ℕ) (x : NumberFormSpace) :
    annihilationSectorsLinear (numberFormCutoff (m+1) x) =
      lp.truncation (fun n => Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum)) m
        (annihilationSectorsLinear x) := by
  apply lp.ext
  funext n
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
    Currying.curry n (numberFormEmbedding (numberFormCutoff (m+1) x) (n+1)) = _
  rw [numberFormEmbedding_cutoff]
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
    Currying.curry n (lp.truncation Fock.Sector (m+1) (numberFormEmbedding x) (n+1)) =
      lp.truncation (fun n => Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum)) m
        (annihilationSectorsLinear x) n
  rw [lp.truncation_apply, lp.truncation_apply]
  by_cases hn : n ≤ m
  · simp only [ite_eq_left hn, ite_eq_left (show n+1 ≤ m+1 by omega)]
    rfl
  · simp only [ite_eq_right hn, ite_eq_right (show ¬n+1 ≤ m+1 by omega), map_zero, smul_zero]

theorem annihilationSectors_cutoff_zero (x : NumberFormSpace) :
    annihilationSectorsLinear (numberFormCutoff 0 x) = 0 := by
  apply lp.ext
  funext n
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
    Currying.curry n (numberFormEmbedding (numberFormCutoff 0 x) (n+1)) = 0
  rw [numberFormEmbedding_cutoff, lp.truncation_apply]
  simp only [ite_eq_right (show ¬n+1 ≤ 0 by omega), map_zero, smul_zero]

theorem annihilationField_cutoff (m : ℕ) (x : NumberFormSpace) :
    annihilationField (numberFormCutoff (m+1) x) =
      (Fock.cutoff m).compLp (annihilationField x) := by
  change bochnerUnitary volume Fock.Sector
    (annihilationSectorsLinear (numberFormCutoff (m+1) x)) =
      (lp.truncation Fock.Sector m).compLp
        (bochnerUnitary volume Fock.Sector (annihilationSectorsLinear x))
  rw [annihilationSectors_cutoff, bochnerUnitary_cutoff]

theorem annihilationField_cutoff_zero (x : NumberFormSpace) :
    annihilationField (numberFormCutoff 0 x) = 0 := by
  change bochnerUnitary volume Fock.Sector
    (annihilationSectorsLinear (numberFormCutoff 0 x)) = 0
  rw [annihilationSectors_cutoff_zero, map_zero]

/-- Exact source projection law, with input at least m+1 and output at least m. -/
theorem annihilationField_highProjection (m : ℕ) (x : NumberFormSpace) :
    annihilationField (numberFormHighProjection (m+1) x) =
      (highSectorProjection m).compLp (annihilationField x) := by
  cases m with
  | zero =>
    change annihilationField (x - numberFormCutoff 0 x) =
      (highSectorProjection 0).compLp (annihilationField x)
    rw [map_sub, annihilationField_cutoff_zero, sub_zero]
    apply Lp.ext
    filter_upwards [(highSectorProjection 0).coeFn_compLp (annihilationField x)] with k hk
    exact hk.symm
  | succ m =>
    change annihilationField (x - numberFormCutoff (m+1) x) =
      (highSectorProjection (m+1)).compLp (annihilationField x)
    rw [map_sub, annihilationField_cutoff]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (annihilationField x) ((Fock.cutoff m).compLp (annihilationField x)),
      (Fock.cutoff m).coeFn_compLp (annihilationField x),
      (highSectorProjection (m+1)).coeFn_compLp (annihilationField x)] with k hs hp hh
    rw [hs, Pi.sub_apply, hp, hh]
    rfl

theorem annihilationField_highProjection_ae (m : ℕ) (x : NumberFormSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      annihilationField (numberFormHighProjection (m+1) x) k =
        highSectorProjection m (annihilationField x k) := by
  rw [annihilationField_highProjection]
  exact (highSectorProjection m).coeFn_compLp (annihilationField x)

theorem annihilationField_of_oneParticle (x : NumberFormSpace) (f : Fock.OneParticleSpace)
    (hx : numberFormEmbedding x = oneParticleInclusion f) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), annihilationField x k = f k • Fock.vacuum := by
  have he : x = numberOneParticleLift f :=
    numberFormEmbedding_injective (hx.trans (numberFormEmbedding_oneParticleLift f).symm)
  rw [he]
  exact annihilationField_oneParticle_ae f

end WeakCoupling.Fock
