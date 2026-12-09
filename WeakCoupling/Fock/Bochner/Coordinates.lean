module

public import MathPhys
public import WeakCoupling.Analysis.HilbertSum.NumberCore
public import WeakCoupling.Analysis.HilbertSum.Limits

/-!
# Bochner spaces and Hilbert-sum coordinates

The Bochner L² space of a Hilbert sum is unitarily identified with the Hilbert sum of
its component L² spaces. Measurable representatives and reconstruction formulas make
this identification usable sector by sector.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

section BochnerSum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

abbrev BochnerSectorSum : Type _ := lp (fun n => Lp (E n) 2 μ) 2
abbrev BochnerFock : Type _ := Lp (lp E 2) 2 μ

omit [∀ n, InnerProductSpace ℂ (E n)] in
lemma sectorRepresentatives_square_integrable (u : BochnerSectorSum μ E) (n : ℕ) :
    Integrable (fun x => ‖u n x‖^2) μ := by
  have h := (Lp.memLp (u n)).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,memLp_one_iff_integrable] using h

lemma sectorRepresentatives_square_summable (u : BochnerSectorSum μ E) :
    Summable (fun n => ∫ x, ‖u n x‖^2 ∂μ) := by
  have h := (WeakCoupling.Analysis.memℓp_two_iff_sq (fun n => u n)).mp (lp.memℓp u)
  simpa only [MathPhys.L2.norm_sq (𝕜 := ℂ)] using h

lemma bochnerReconstruction_exists (u : BochnerSectorSum μ E) :
    ∃ U : BochnerFock μ E, (∀ᵐ x ∂μ, ∀ n, U x n = u n x) ∧
      ‖U‖^2 = ‖u‖^2 := by
  obtain ⟨U,hU,hN⟩ := WeakCoupling.Analysis.reconstruction_from_real_integrals
    (fun n => (Lp.stronglyMeasurable (u n)).aestronglyMeasurable)
    (sectorRepresentatives_square_integrable μ E u)
    (sectorRepresentatives_square_summable μ E u)
  refine ⟨U,hU,?_⟩
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ),hN,WeakCoupling.Analysis.lp_norm_sq]
  apply tsum_congr
  intro n
  exact (MathPhys.L2.norm_sq (𝕜 := ℂ) (u n)).symm

def bochnerCoordinate (n : ℕ) : BochnerFock μ E →L[ℂ] Lp (E n) 2 μ :=
  (lp.evalCLM ℂ E 2 n).compLpL (p := 2) (μ := μ)

lemma bochnerCoordinate_ae (U : BochnerFock μ E) :
    ∀ᵐ x ∂μ, ∀ n, bochnerCoordinate μ E n U x = U x n :=
  ae_all_iff.mpr (fun n => (lp.evalCLM ℂ E 2 n).coeFn_compLp U)

lemma bochnerCoordinate_ext {U V : BochnerFock μ E}
    (h : ∀ n, bochnerCoordinate μ E n U = bochnerCoordinate μ E n V) : U = V := by
  apply Lp.ext
  filter_upwards [bochnerCoordinate_ae μ E U,bochnerCoordinate_ae μ E V] with x hx hy
  apply lp.ext
  funext n
  rw [← hx n,← hy n,h n]

def bochnerReconstruct (u : BochnerSectorSum μ E) : BochnerFock μ E :=
  (bochnerReconstruction_exists μ E u).choose
lemma bochnerReconstruct_ae (u : BochnerSectorSum μ E) :
    ∀ᵐ x ∂μ, ∀ n, bochnerReconstruct μ E u x n = u n x :=
  (bochnerReconstruction_exists μ E u).choose_spec.1
lemma bochnerReconstruct_norm_sq (u : BochnerSectorSum μ E) :
    ‖bochnerReconstruct μ E u‖^2 = ‖u‖^2 :=
  (bochnerReconstruction_exists μ E u).choose_spec.2

lemma bochnerCoordinate_reconstruct (u : BochnerSectorSum μ E) (n : ℕ) :
    bochnerCoordinate μ E n (bochnerReconstruct μ E u) = u n := by
  apply Lp.ext
  filter_upwards [bochnerCoordinate_ae μ E (bochnerReconstruct μ E u),
    bochnerReconstruct_ae μ E u] with x hx hy
  exact (hx n).trans (hy n)

def bochnerReconstructLinear : BochnerSectorSum μ E →ₗ[ℂ] BochnerFock μ E where
  toFun := bochnerReconstruct μ E
  map_add' u v := by
    apply bochnerCoordinate_ext μ E
    intro n
    rw [map_add,bochnerCoordinate_reconstruct,bochnerCoordinate_reconstruct,bochnerCoordinate_reconstruct]
    rfl
  map_smul' c u := by
    apply bochnerCoordinate_ext μ E
    intro n
    rw [map_smul,bochnerCoordinate_reconstruct,bochnerCoordinate_reconstruct]
    rfl

def bochnerReconstructIsometry : BochnerSectorSum μ E →ₗᵢ[ℂ] BochnerFock μ E where
  toLinearMap := bochnerReconstructLinear μ E
  norm_map' u := by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (bochnerReconstruct_norm_sq μ E u)

lemma bochnerCoordinate_norm_integral (U : BochnerFock μ E) (n : ℕ) :
    ENNReal.ofReal (‖bochnerCoordinate μ E n U‖^2) =
      ∫⁻ x, ENNReal.ofReal (‖bochnerCoordinate μ E n U x‖^2) ∂μ := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply ofReal_integral_eq_lintegral_ofReal
  · have h := (Lp.memLp (bochnerCoordinate μ E n U)).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,memLp_one_iff_integrable] using h
  · exact Eventually.of_forall (fun _ => sq_nonneg _)

lemma bochnerCoordinates_square_lintegral (U : BochnerFock μ E) :
    (∑' n, ENNReal.ofReal (‖bochnerCoordinate μ E n U‖^2)) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖^2) ∂μ := by
  simp_rw [bochnerCoordinate_norm_integral]
  have ht : (∫⁻ x, ∑' n, ENNReal.ofReal (‖bochnerCoordinate μ E n U x‖^2) ∂μ) =
      ∑' n, ∫⁻ x, ENNReal.ofReal (‖bochnerCoordinate μ E n U x‖^2) ∂μ :=
    lintegral_tsum (fun n => ((Lp.stronglyMeasurable
      (bochnerCoordinate μ E n U)).norm.pow 2).aemeasurable.ennreal_ofReal)
  rw [← ht]
  apply lintegral_congr_ae
  filter_upwards [bochnerCoordinate_ae μ E U] with x hx
  simp_rw [hx]
  rw [WeakCoupling.Analysis.lp_norm_sq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    ((WeakCoupling.Analysis.memℓp_two_iff_sq _).mp (lp.memℓp (U x)))).symm

lemma bochnerCoordinates_memℓp (U : BochnerFock μ E) :
    Memℓp (fun n => bochnerCoordinate μ E n U) 2 := by
  have hi : Integrable (fun x => ‖U x‖^2) μ := by
    have h := (Lp.memLp U).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,memLp_one_iff_integrable] using h
  have hf : (∫⁻ x, ENNReal.ofReal (‖U x‖^2) ∂μ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mp hi.2
  have hs := ENNReal.summable_toReal (by
    rw [bochnerCoordinates_square_lintegral μ E U]
    exact ne_of_lt hf)
  apply (WeakCoupling.Analysis.memℓp_two_iff_sq _).mpr
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

def bochnerDecompose (U : BochnerFock μ E) : BochnerSectorSum μ E :=
  ⟨fun n => bochnerCoordinate μ E n U,bochnerCoordinates_memℓp μ E U⟩

lemma bochnerReconstruct_decompose (U : BochnerFock μ E) :
    bochnerReconstruct μ E (bochnerDecompose μ E U) = U := by
  apply bochnerCoordinate_ext μ E
  intro n
  exact bochnerCoordinate_reconstruct μ E (bochnerDecompose μ E U) n

def bochnerUnitary : BochnerSectorSum μ E ≃ₗᵢ[ℂ] BochnerFock μ E :=
  LinearIsometryEquiv.ofSurjective (bochnerReconstructIsometry μ E)
    (fun U => ⟨bochnerDecompose μ E U,bochnerReconstruct_decompose μ E U⟩)

lemma bochnerCoordinate_single (n j : ℕ) (f : Lp (E n) 2 μ) :
    bochnerCoordinate μ E j ((lp.singleContinuousLinearMap ℂ E 2 n).compLp f) =
      (lp.single 2 n f : BochnerSectorSum μ E) j := by
  apply Lp.ext
  by_cases hj : j = n
  · subst j
    filter_upwards [bochnerCoordinate_ae μ E ((lp.singleContinuousLinearMap ℂ E 2 n).compLp f),
      (lp.singleContinuousLinearMap ℂ E 2 n).coeFn_compLp f] with x hx hy
    rw [hx n,hy,lp.single_apply_self]
    exact lp.single_apply_self 2 n (f x)
  · filter_upwards [bochnerCoordinate_ae μ E ((lp.singleContinuousLinearMap ℂ E 2 n).compLp f),
      (lp.singleContinuousLinearMap ℂ E 2 n).coeFn_compLp f,
      (Lp.coeFn_zero (E := E j) (p := 2) (μ := μ))] with x hx hy hz
    rw [hx j,hy,lp.single_apply_ne _ _ _ hj]
    change lp.single 2 n (f x) j = (0 : Lp (E j) 2 μ) x
    rw [lp.single_apply_ne _ _ _ hj,hz]
    rfl

lemma bochnerUnitary_single (n : ℕ) (f : Lp (E n) 2 μ) :
    bochnerUnitary μ E (lp.single 2 n f) =
      (lp.singleContinuousLinearMap ℂ E 2 n).compLp f := by
  apply bochnerCoordinate_ext μ E
  intro j
  change bochnerCoordinate μ E j (bochnerReconstruct μ E (lp.single 2 n f)) = _
  rw [bochnerCoordinate_reconstruct,bochnerCoordinate_single]

set_option backward.isDefEq.respectTransparency.types false in

lemma bochnerCoordinate_unitary (u : BochnerSectorSum μ E) (n : ℕ) :
    bochnerCoordinate μ E n (bochnerUnitary μ E u) = u n :=
  bochnerCoordinate_reconstruct μ E u n

lemma bochnerCoordinate_cutoff (m n : ℕ) (U : BochnerFock μ E) :
    bochnerCoordinate μ E n ((lp.truncation E m).compLp U) =
      if n ≤ m then bochnerCoordinate μ E n U else 0 := by
  apply Lp.ext
  filter_upwards [bochnerCoordinate_ae μ E ((lp.truncation E m).compLp U),
    (lp.truncation E m).coeFn_compLp U,bochnerCoordinate_ae μ E U,
    (Lp.coeFn_zero (E := E n) (p := 2) (μ := μ))] with x hx hy hu hz
  rw [hx n,hy,lp.truncation_apply]
  by_cases hn : n ≤ m
  · simp only [ite_eq_left hn]
    exact (hu n).symm
  · simp only [ite_eq_right hn]
    exact hz.symm

lemma bochnerUnitary_cutoff (m : ℕ) (u : BochnerSectorSum μ E) :
    bochnerUnitary μ E (lp.truncation (fun n => Lp (E n) 2 μ) m u) =
      (lp.truncation E m).compLp (bochnerUnitary μ E u) := by
  apply bochnerCoordinate_ext μ E
  intro n
  rw [bochnerCoordinate_unitary,lp.truncation_apply,bochnerCoordinate_cutoff,bochnerCoordinate_unitary]

end BochnerSum

end WeakCoupling.Fock
