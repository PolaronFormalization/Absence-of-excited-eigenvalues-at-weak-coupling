module

public import WeakCoupling.Fock.Field.Domain
public import WeakCoupling.Interaction.Coefficients.Estimates
public import Froehlich.Coupling.Coefficient

/-!
# Form Factor

The signed Fröhlich form factor and its restriction to a closed ultraviolet ball.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace WeakCoupling.Interaction

theorem formFactor_zero (g : ℝ) : Froehlich.Signed.formFactor g 0 = 0 := by
  simp [Froehlich.Signed.formFactor]

theorem formFactor_zero_coupling (k : Fock.Momentum) : Froehlich.Signed.formFactor 0 k = 0 := by
  simp [Froehlich.Signed.formFactor]

theorem formFactor_measurable (g : ℝ) : Measurable (Froehlich.Signed.formFactor g) := by
  unfold Froehlich.Signed.formFactor
  fun_prop

theorem formFactor_even (g : ℝ) (k : Fock.Momentum) :
    Froehlich.Signed.formFactor g (-k) = Froehlich.Signed.formFactor g k := by simp [Froehlich.Signed.formFactor]

/-- Exact everywhere, including the origin and zero coupling. -/
theorem formFactor_eq_signed (g : ℝ) (k : Fock.Momentum) :
    Froehlich.Signed.formFactor g k = Froehlich.couplingSign g * Coefficients.formFactor (g^2) k := by
  unfold Froehlich.Signed.formFactor Coefficients.formFactor
  rw [Real.sqrt_sq_eq_abs, ← mul_div_assoc, Froehlich.couplingSign_mul_abs]

theorem cutoffFormFactor_eq_signed (g Λ : ℝ) (k : Fock.Momentum) :
    Froehlich.Signed.cutoffFormFactor g Λ k = Froehlich.couplingSign g * Coefficients.cutoff (g^2) Λ k := by
  unfold Froehlich.Signed.cutoffFormFactor Coefficients.cutoff
  by_cases hk : ‖k‖ ≤ Λ
  · simp only [ite_eq_left hk]
    exact formFactor_eq_signed g k
  · simp only [ite_eq_right hk, mul_zero]

theorem cutoffFormFactor_zero (g Λ : ℝ) : Froehlich.Signed.cutoffFormFactor g Λ 0 = 0 := by
  simp [Froehlich.Signed.cutoffFormFactor, formFactor_zero]

theorem cutoffFormFactor_zero_coupling (Λ : ℝ) (k : Fock.Momentum) :
    Froehlich.Signed.cutoffFormFactor 0 Λ k = 0 := by simp [Froehlich.Signed.cutoffFormFactor, formFactor_zero_coupling]

/-- The square-integrable cutoff coefficient, normalized by the signed coupling. -/
def cutoffFormFactorL2 (g Λ : ℝ) (hΛ : 0 < Λ) : Fock.OneParticleSpace :=
  (Froehlich.couplingSign g : ℂ) • Coefficients.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ

theorem cutoffFormFactorL2_ae (g Λ : ℝ) (hΛ : 0 < Λ) :
    cutoffFormFactorL2 g Λ hΛ =ᵐ[(volume : Measure Fock.Momentum)]
      (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ)) := by
  filter_upwards [Lp.coeFn_smul (Froehlich.couplingSign g : ℂ)
    (Coefficients.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ),
    Coefficients.cutoffL2_ae (g^2) Λ (sq_nonneg g) hΛ] with k hs hg
  change ((Froehlich.couplingSign g : ℂ) • Coefficients.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ) k =
    (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ)
  rw [hs, Pi.smul_apply, hg]
  change (Froehlich.couplingSign g : ℂ) * (Coefficients.cutoff (g^2) Λ k : ℂ) = (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ)
  rw [← Complex.ofReal_mul, ← cutoffFormFactor_eq_signed]

theorem cutoffFormFactor_memLp (g Λ : ℝ) (hΛ : 0 < Λ) :
    MemLp (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ)) 2 (volume : Measure Fock.Momentum) :=
  (Lp.memLp (cutoffFormFactorL2 g Λ hΛ)).ae_eq (cutoffFormFactorL2_ae g Λ hΛ)

theorem cutoffFormFactorL2_norm_sq (g Λ : ℝ) (hΛ : 0 < Λ) :
    ‖cutoffFormFactorL2 g Λ hΛ‖ ^ 2 ≤ 7 * Analysis.Measure.unitBallVolume * g^2 * Λ := by
  change ‖(Froehlich.couplingSign g : ℂ) • Coefficients.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Froehlich.couplingSign_norm, one_pow, one_mul]
  exact Coefficients.cutoffL2_norm_sq (g^2) Λ (sq_nonneg g) hΛ

theorem ordinaryKernel_smul (c : ℂ) (f : Fock.OneParticleSpace) :
    Fock.scalarSmearingKernel (c • f) = c • Fock.scalarSmearingKernel f := by
  apply ContinuousLinearMap.ext
  intro z
  change z • (c • f) = c • (z • f)
  exact smul_comm z c f

theorem kernelCreationRaw_smul (c : ℂ) (F : Fock.OperatorValuedBosonKernel ℂ) (n : ℕ)
    (u : Fock.KernelSector ℂ n) :
    Fock.kernelCreationRaw (c • F) n u = c • Fock.kernelCreationRaw F n u := by
  change (Fock.kernelSplit (E := ℂ) n).symm
    (Analysis.L2.amplify (Fock.sectorMeasure n) (c • F) u) =
      c • (Fock.kernelSplit (E := ℂ) n).symm
        (Analysis.L2.amplify (Fock.sectorMeasure n) F u)
  have hs : Analysis.L2.amplify (Fock.sectorMeasure n) (c • F) =
      c • Analysis.L2.amplify (Fock.sectorMeasure n) F :=
    (Analysis.L2.amplificationLinear (Fock.sectorMeasure n)).map_smul c F
  rw [hs]
  change (Fock.kernelSplit (E := ℂ) n).symm
    (c • Analysis.L2.amplify (Fock.sectorMeasure n) F u) = _
  exact map_smul _ c _

theorem kernelCreation_smul (c : ℂ) (F : Fock.OperatorValuedBosonKernel ℂ) (n : ℕ)
    (u : Fock.kernelFixed (E := ℂ) n) :
    Fock.kernelCreation (c • F) n u = c • Fock.kernelCreation F n u := by
  apply Subtype.ext
  change (Fock.kernelCreation (c • F) n u : Fock.KernelSector ℂ (n+1)) =
    c • (Fock.kernelCreation F n u : Fock.KernelSector ℂ (n+1))
  rw [Fock.kernelCreation_value, Fock.kernelCreation_value, kernelCreationRaw_smul, map_smul]
  exact smul_comm (Real.sqrt (n+1 : ℕ) : ℂ) c _

theorem ordinarySectorCreation_smul (c : ℂ) (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.Sector n) :
    Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel (c • f)) n u =
      c • Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n u := by
  change (Fock.ordinarySectorKernel (n+1)).symm
    (Fock.kernelCreation (Fock.scalarSmearingKernel (c • f)) n (Fock.ordinarySectorKernel n u)) =
      c • (Fock.ordinarySectorKernel (n+1)).symm
        (Fock.kernelCreation (Fock.scalarSmearingKernel f) n (Fock.ordinarySectorKernel n u))
  rw [ordinaryKernel_smul, kernelCreation_smul, map_smul]

theorem creationRestriction_smul_kernel (c : ℂ) (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.creationRestriction (c • f) x = c • Fock.Field.creationRestriction f x := by
  apply lp.ext
  funext n
  change Fock.smearedCreation (c • f)
    (Fock.smearedCreationRootInput (c • f) (Fock.numberFormRootInput x)) n =
      c • Fock.smearedCreation f
        (Fock.smearedCreationRootInput f (Fock.numberFormRootInput x)) n
  cases n with
  | zero => rw [Fock.smearedCreation_zero, Fock.smearedCreation_zero, smul_zero]
  | succ n =>
    rw [Fock.smearedCreation_succ, Fock.smearedCreation_succ]
    exact ordinarySectorCreation_smul c f n (Fock.numberFormEmbedding x n)

/-- The annihilation restriction is conjugate-linear in its smearing function. -/
theorem annihilationRestriction_smul_kernel (c : ℂ) (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.annihilationRestriction (c • f) x = (starRingEnd ℂ) c • Fock.Field.annihilationRestriction f x := by
  rw [Fock.Field.annihilationRestriction_integral, Fock.Field.annihilationRestriction_integral]
  calc
    _ = ∫ k, (starRingEnd ℂ) c • ((starRingEnd ℂ) (f k) • Fock.annihilationField x k) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f] with k hk
      simp only [Pi.smul_apply] at hk
      rw [hk]
      change (starRingEnd ℂ) (c * f k) • Fock.annihilationField x k =
        (starRingEnd ℂ) c • ((starRingEnd ℂ) (f k) • Fock.annihilationField x k)
      rw [map_mul, smul_smul]
    _ = _ := integral_smul _ _

theorem fieldRestriction_real_smul_kernel (r : ℝ) (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.fieldRestriction ((r : ℂ) • f) x = (r : ℂ) • Fock.Field.fieldRestriction f x := by
  change Fock.Field.annihilationRestriction ((r : ℂ) • f) x + Fock.Field.creationRestriction ((r : ℂ) • f) x =
    (r : ℂ) • (Fock.Field.annihilationRestriction f x + Fock.Field.creationRestriction f x)
  rw [annihilationRestriction_smul_kernel, creationRestriction_smul_kernel]
  have hs : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := by
    exact Complex.conj_ofReal r
  rw [hs, smul_add]

theorem ordinaryField_real_smul_kernel (r : ℝ) (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.initialSmearedField ((r : ℂ) • f) (Fock.numberFormRootInput x) =
      (r : ℂ) • Fock.initialSmearedField f (Fock.numberFormRootInput x) := by
  calc
    _ = Fock.Field.fieldRestriction ((r : ℂ) • f) x := (Fock.Field.fieldRestriction_eq_ordinaryField _ x).symm
    _ = (r : ℂ) • Fock.Field.fieldRestriction f x := fieldRestriction_real_smul_kernel r f x
    _ = _ := congrArg ((r : ℂ) • ·) (Fock.Field.fieldRestriction_eq_ordinaryField f x)

theorem cutoffField_eq_signed (g Λ : ℝ) (hΛ : 0 < Λ) (x : Fock.NumberFormSpace) :
    Fock.initialSmearedField (cutoffFormFactorL2 g Λ hΛ) (Fock.numberFormRootInput x) =
      (Froehlich.couplingSign g : ℂ) • Fock.initialSmearedField
        (Coefficients.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ) (Fock.numberFormRootInput x) :=
  ordinaryField_real_smul_kernel (Froehlich.couplingSign g)
    (Coefficients.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ) x

end WeakCoupling.Interaction
