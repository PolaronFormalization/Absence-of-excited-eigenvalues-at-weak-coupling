module

public import WeakCoupling.Analysis.L2.Amplification

/-!
# Pairing and contraction on product spaces

Bochner contraction commutes with continuous linear maps and has explicit formulas on
tensor products. Scalar contraction and interchange of product coordinates provide the
identities used to relate sector kernels to smeared fields.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace WeakCoupling.Fock.Field

section Contraction
variable {Y E F : Type*} [MeasurableSpace Y] (μ : Measure Y)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem contraction_natural (T : E →L[ℂ] F) (f : Lp ℂ 2 μ) (u : Lp E 2 μ) :
    T (Analysis.L2.contraction μ f u) = Analysis.L2.contraction μ f (Analysis.L2.amplify μ T u) := by
  change T (∫ y, (starRingEnd ℂ) (f y) • u y ∂μ) =
    ∫ y, (starRingEnd ℂ) (f y) • Analysis.L2.amplify μ T u y ∂μ
  rw [← T.integral_comp_comm (Analysis.L2.contraction_integrable μ f u)]
  apply integral_congr_ae
  filter_upwards [Analysis.L2.amplify_ae μ T u] with y hy
  rw [hy, map_smul]

theorem contraction_tensor (f g : Lp ℂ 2 μ) (w : E) :
    Analysis.L2.contraction μ f (Analysis.L2.tensorEmbedding μ g w) = ⟪f,g⟫_ℂ • w := by
  change (∫ y, (starRingEnd ℂ) (f y) • Analysis.L2.tensorEmbedding μ g w y ∂μ) = _
  calc
    _ = ∫ y, ((starRingEnd ℂ) (f y) * g y) • w ∂μ := by
      apply integral_congr_ae
      filter_upwards [Analysis.L2.tensorEmbedding_ae μ g w] with y hy
      rw [hy, smul_smul]
    _ = (∫ y, (starRingEnd ℂ) (f y) * g y ∂μ) • w := integral_smul_const _ _
    _ = ⟪f,g⟫_ℂ • w := by
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by simp only [RCLike.inner_apply]; ring)

theorem contraction_scalar (f g : Lp ℂ 2 μ) : Analysis.L2.contraction μ f g = ⟪f,g⟫_ℂ := by
  change (∫ y, (starRingEnd ℂ) (f y) • g y ∂μ) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by simp only [smul_eq_mul, RCLike.inner_apply]; ring)

theorem tensorEmbedding_scalar (g : Lp ℂ 2 μ) (c : ℂ) :
    Analysis.L2.tensorEmbedding μ g c = c • g := by
  apply Lp.ext
  filter_upwards [Analysis.L2.tensorEmbedding_ae μ g c, Lp.coeFn_smul c g] with y hy hc
  rw [hy, hc]
  change g y * c = c * g y
  ring
end Contraction

section SwapContraction
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

theorem swapProduct_productFunction (g : Lp ℂ 2 μ) (w : Lp ℂ 2 ν) :
    Analysis.L2.swapProduct μ ν (Analysis.L2.productFunction μ ν g w) =
      Analysis.L2.productFunction ν μ w g := by
  have hswap : MeasurePreserving (Prod.swap : Z × Y → Y × Z) (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  apply Lp.ext
  filter_upwards [Analysis.L2.swapProduct_ae μ ν (Analysis.L2.productFunction μ ν g w),
    hswap.quasiMeasurePreserving.ae (Analysis.L2.productFunction_ae μ ν g w),
    Analysis.L2.productFunction_ae ν μ w g] with p hp hg hw
  rw [hp, hg, hw]
  change g p.2 * w p.1 = w p.1 * g p.2
  ring

/-- Outer contraction of the curried scalar product equals the spectator
contraction after exchanging coordinates. All maps act on L² classes. -/
theorem contraction_inverseProduct_swap (f : Lp ℂ 2 μ) (v : Lp ℂ 2 (μ.prod ν)) :
    Analysis.L2.contraction μ f ((Analysis.L2.productUnitary μ ν).symm v) =
      Analysis.L2.spectatorContraction ν μ f (Analysis.L2.swapProduct μ ν v) := by
  let U := Analysis.L2.productUnitary (E := ℂ) μ ν
  let A : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
    (Analysis.L2.contraction μ f).comp U.symm.toLinearIsometry.toContinuousLinearMap
  let B : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 ν :=
    (Analysis.L2.spectatorContraction ν μ f).comp
      (Analysis.L2.swapProduct (E := ℂ) μ ν).toLinearIsometry.toContinuousLinearMap
  have hAB : A = B := by
    apply MathPhys.L2.product_map_ext μ ν
    intro S T hS hT hSf hTf c
    rw [← Analysis.L2.productFunction_indicator μ ν S T hS hT hSf hTf c]
    let g := indicatorConstLp 2 hS hSf (1 : ℂ)
    let w := indicatorConstLp 2 hT hTf c
    change Analysis.L2.contraction μ f (U.symm (Analysis.L2.productFunction μ ν g w)) =
      Analysis.L2.spectatorContraction ν μ f (Analysis.L2.swapProduct μ ν (Analysis.L2.productFunction μ ν g w))
    have hi : U.symm (Analysis.L2.productFunction μ ν g w) = Analysis.L2.tensorEmbedding μ g w := by
      apply U.injective
      rw [LinearIsometryEquiv.apply_symm_apply, Analysis.L2.productUnitary_tensor]
    rw [hi, contraction_tensor, swapProduct_productFunction,
      Analysis.L2.spectatorContraction_productFunction, contraction_scalar, tensorEmbedding_scalar]
  exact congrArg (fun T => T v) hAB

end SwapContraction
end WeakCoupling.Fock.Field
