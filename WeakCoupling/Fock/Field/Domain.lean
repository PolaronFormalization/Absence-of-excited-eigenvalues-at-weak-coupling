module

public import WeakCoupling.Fock.NumberSpace
public import WeakCoupling.Fock.Field.ProductPairing
public import WeakCoupling.Fock.Kernel.Field

/-!
# Smeared fields on the number form space

Creation and annihilation restrict to bounded maps from the number form space into Fock
space. Their sharp number-energy bounds, agreement with the ordinary field, and
contraction and integral formulas fix their domains and actions.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace WeakCoupling.Fock.Field

def numberRootLinear : Fock.NumberFormSpace →ₗ[ℂ]
    (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain where
  toFun := Fock.numberFormRootInput
  map_add' x y := Subtype.ext (Fock.numberFormEmbedding.map_add x y)
  map_smul' c x := Subtype.ext (Fock.numberFormEmbedding.map_smul c x)

def annihilationRootInclusion (f : Fock.OneParticleSpace) :
    (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain →ₗ[ℂ] (Fock.smearedAnnihilation f).domain :=
  Submodule.inclusion (fun u hu => (Fock.smearedAnnihilationRootInput f ⟨u,hu⟩).property)

def creationRootInclusion (f : Fock.OneParticleSpace) :
    (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain →ₗ[ℂ] (Fock.smearedCreation f).domain :=
  Submodule.inclusion (fun u hu => (Fock.smearedCreationRootInput f ⟨u,hu⟩).property)

def annihilationRestrictionLinear (f : Fock.OneParticleSpace) : Fock.NumberFormSpace →ₗ[ℂ] Fock.Space :=
  (Fock.smearedAnnihilation f).toFun.comp ((annihilationRootInclusion f).comp numberRootLinear)

def creationRestrictionLinear (f : Fock.OneParticleSpace) : Fock.NumberFormSpace →ₗ[ℂ] Fock.Space :=
  (Fock.smearedCreation f).toFun.comp ((creationRootInclusion f).comp numberRootLinear)

theorem annihilationRestrictionLinear_apply (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    annihilationRestrictionLinear f x = Fock.smearedAnnihilation f
      (Fock.smearedAnnihilationRootInput f (Fock.numberFormRootInput x)) := rfl

theorem creationRestrictionLinear_apply (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    creationRestrictionLinear f x = Fock.smearedCreation f
      (Fock.smearedCreationRootInput f (Fock.numberFormRootInput x)) := rfl

theorem ordinaryKernel_norm (f : Fock.OneParticleSpace) : ‖Fock.scalarSmearingKernel f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℂ) f

theorem annihilationRestriction_sharp_bound (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    ‖annihilationRestrictionLinear f x‖ ≤ ‖f‖ *
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput x)‖ := by
  have h := Fock.annihilation_root_norm Fock.ordinarySectorKernel
    (Fock.scalarSmearingKernel f) (Fock.numberFormRootInput x)
  change ‖annihilationRestrictionLinear f x‖ ≤ ‖Fock.scalarSmearingKernel f‖ *
    ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput x)‖ at h
  rw [ordinaryKernel_norm] at h
  exact h

theorem creationRestriction_sharp_bound (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    ‖creationRestrictionLinear f x‖ ≤ ‖f‖ *
      ‖Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
        (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity) (Fock.numberFormRootInput x))‖ := by
  have h := Fock.creation_root_norm Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f)
    (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity) (Fock.numberFormRootInput x))
  change ‖creationRestrictionLinear f x‖ ≤ ‖Fock.scalarSmearingKernel f‖ *
    ‖Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
      (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity) (Fock.numberFormRootInput x))‖ at h
  rw [ordinaryKernel_norm] at h
  exact h

theorem shiftedNumberRoot_numberForm (x : Fock.NumberFormSpace) :
    Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
      (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity) (Fock.numberFormRootInput x)) =
        (show Fock.Space from x) :=
  Fock.numberFormGraph.product_embedding x

theorem numberFormRoot_norm_le (x : Fock.NumberFormSpace) :
    ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput x)‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := Fock.numberForm_norm_identity x
  nlinarith [sq_nonneg ‖Fock.numberFormEmbedding x‖]

theorem annihilationRestriction_bound (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    ‖annihilationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖ :=
  (annihilationRestriction_sharp_bound f x).trans
    (mul_le_mul_of_nonneg_left (numberFormRoot_norm_le x) (norm_nonneg f))

theorem creationRestriction_bound (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    ‖creationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖ := by
  have h := creationRestriction_sharp_bound f x
  rw [shiftedNumberRoot_numberForm] at h
  exact h

def annihilationRestriction (f : Fock.OneParticleSpace) : Fock.NumberFormSpace →L[ℂ] Fock.Space :=
  (annihilationRestrictionLinear f).mkContinuous ‖f‖ (annihilationRestriction_bound f)

def creationRestriction (f : Fock.OneParticleSpace) : Fock.NumberFormSpace →L[ℂ] Fock.Space :=
  (creationRestrictionLinear f).mkContinuous ‖f‖ (creationRestriction_bound f)

theorem annihilationRestriction_opNorm (f : Fock.OneParticleSpace) : ‖annihilationRestriction f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  change ‖annihilationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖
  exact annihilationRestriction_bound f x

theorem creationRestriction_opNorm (f : Fock.OneParticleSpace) : ‖creationRestriction f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  change ‖creationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖
  exact creationRestriction_bound f x

theorem annihilationRestriction_apply (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    annihilationRestriction f x = Fock.smearedAnnihilation f
      (Fock.smearedAnnihilationRootInput f (Fock.numberFormRootInput x)) := rfl

theorem creationRestriction_apply (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    creationRestriction f x = Fock.smearedCreation f
      (Fock.smearedCreationRootInput f (Fock.numberFormRootInput x)) := rfl

def fieldRestriction (f : Fock.OneParticleSpace) : Fock.NumberFormSpace →L[ℂ] Fock.Space :=
  annihilationRestriction f + creationRestriction f

theorem fieldRestriction_eq_ordinaryField (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    fieldRestriction f x = Fock.initialSmearedField f (Fock.numberFormRootInput x) := by
  change Fock.smearedAnnihilation f (Fock.smearedAnnihilationRootInput f (Fock.numberFormRootInput x)) +
    Fock.smearedCreation f (Fock.smearedCreationRootInput f (Fock.numberFormRootInput x)) = _
  exact (Fock.initialSmearedField_action f (Fock.numberFormRootInput x)).symm

theorem ordinaryKernel_adjoint (f : Fock.OneParticleSpace) :
    (Fock.scalarSmearingKernel f).adjoint = Analysis.L2.contraction volume f := by
  ext g
  change (ContinuousLinearMap.toSpanSingleton ℂ f).adjoint g = _
  rw [ContinuousLinearMap.adjoint_toSpanSingleton]
  exact (contraction_scalar volume f g).symm

theorem kernelAnnihilationRaw_contraction (f : Fock.OneParticleSpace) (n : ℕ)
    (v : Fock.AmbientSector (n+1)) :
    Fock.kernelAnnihilationRaw (Fock.scalarSmearingKernel f) n v =
      Analysis.L2.contraction volume f (Fock.Currying.ambientCurry n v) := by
  change Analysis.L2.amplify (Fock.sectorMeasure n) (Fock.scalarSmearingKernel f).adjoint
    ((Analysis.L2.productUnitary (E := ℂ) (Fock.sectorMeasure n) volume).symm
      (Analysis.L2.swapProduct volume (Fock.sectorMeasure n) (Fock.splitUnitary n 0 v))) =
    Analysis.L2.contraction volume f
      ((Analysis.L2.productUnitary (E := ℂ) volume (Fock.sectorMeasure n)).symm (Fock.splitUnitary n 0 v))
  rw [ordinaryKernel_adjoint, ← Analysis.L2.spectatorContraction_identification]
  exact (contraction_inverseProduct_swap volume (Fock.sectorMeasure n) f
    (Fock.splitUnitary n 0 v)).symm

theorem ordinarySectorAnnihilation_contraction (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.Sector (n+1)) :
    Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n u =
      Analysis.L2.contraction volume f
        ((Real.sqrt (n+1 : ℕ) : ℂ) • Fock.Currying.curry n u) := by
  let J : Fock.Sector n →ₗᵢ[ℂ] Fock.AmbientSector n :=
    (Fock.kernelFixedInclusion n).comp (Fock.ordinarySectorKernel n).toLinearIsometry
  apply J.injective
  have hJ : Analysis.L2.amplify volume J.toContinuousLinearMap (Fock.Currying.curry n u) =
      Fock.Currying.sectorToAmbient n u := by
    apply Lp.ext
    filter_upwards [Analysis.L2.amplify_ae volume J.toContinuousLinearMap (Fock.Currying.curry n u),
      Fock.Currying.curry_kernelRepresentative_ae n u] with k hk hr
    rw [hk]
    exact hr
  have hleft : J (Fock.sectorAnnihilation Fock.ordinarySectorKernel
      (Fock.scalarSmearingKernel f) n u) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • Analysis.L2.contraction volume f (Fock.Currying.sectorToAmbient n u) := by
    change Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n
      ((Fock.ordinarySectorKernel n).symm (Fock.kernelAnnihilation
        (Fock.scalarSmearingKernel f) n (Fock.ordinarySectorKernel (n+1) u)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (Fock.kernelAnnihilation (Fock.scalarSmearingKernel f) n
      (Fock.ordinarySectorKernel (n+1) u) : Fock.KernelSector ℂ n) = _
    rw [Fock.kernelAnnihilation_value]
    have hv : (Fock.ordinarySectorKernel (n+1) u : Fock.KernelSector ℂ (n+1)) =
        Fock.sectorInclusion n u := rfl
    rw [hv, kernelAnnihilationRaw_contraction]
    rfl
  have hright : J (Analysis.L2.contraction volume f
      ((Real.sqrt (n+1 : ℕ) : ℂ) • Fock.Currying.curry n u)) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • Analysis.L2.contraction volume f (Fock.Currying.sectorToAmbient n u) := by
    change J.toContinuousLinearMap (Analysis.L2.contraction volume f
      ((Real.sqrt (n+1 : ℕ) : ℂ) • Fock.Currying.curry n u)) = _
    rw [contraction_natural, map_smul, hJ, map_smul]
  exact hleft.trans hright.symm

/-- Maximal annihilation on the physical root-number input equals the
Bochner contraction of the new momentum-indexed field. -/
theorem annihilationRestriction_eq_contraction (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    annihilationRestriction f x = Analysis.L2.contraction volume f (Fock.annihilationField x) := by
  apply lp.ext
  funext n
  rw [annihilationRestriction_apply, Fock.smearedAnnihilation_apply]
  change Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
    (Fock.numberFormEmbedding x (n+1)) = (Analysis.L2.contraction volume f (Fock.annihilationField x)) n
  have hn := contraction_natural volume (lp.evalCLM ℂ Fock.Sector 2 n) f (Fock.annihilationField x)
  have hc : Analysis.L2.amplify volume (lp.evalCLM ℂ Fock.Sector 2 n) (Fock.annihilationField x) =
      Fock.annihilationSector n x := Fock.annihilationField_component x n
  rw [hc] at hn
  calc
    _ = Analysis.L2.contraction volume f (Fock.annihilationSector n x) :=
      ordinarySectorAnnihilation_contraction f n (Fock.numberFormEmbedding x (n+1))
    _ = _ := hn.symm

theorem annihilationRestriction_integrable (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k) • Fock.annihilationField x k) volume :=
  Analysis.L2.contraction_integrable volume f (Fock.annihilationField x)

theorem annihilationRestriction_integral (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    annihilationRestriction f x = ∫ k, (starRingEnd ℂ) (f k) • Fock.annihilationField x k := by
  rw [annihilationRestriction_eq_contraction]
  rfl

end WeakCoupling.Fock.Field
