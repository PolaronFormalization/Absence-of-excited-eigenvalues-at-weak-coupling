module

public import WeakCoupling.SelfEnergy.CoordinateHessian

/-!
# Transporting the Hessian

The fixed Euclidean coordinate chart transports the second Fréchet derivative between coordinate space and physical momentum space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.SelfEnergy

theorem hessian_linearChart (F : Fock.Momentum → ℝ) (hF : ContDiff ℝ 2 F)
    (L : (Fin 3 → ℝ) →L[ℝ] Fock.Momentum) (q u v : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ (fun t => F (L t))) q u v =
      fderiv ℝ (fderiv ℝ F) (L q) (L u) (L v) := by
  let W : (Fock.Momentum →L[ℝ] ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) Fock.Momentum ℝ).flip L
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have he : fderiv ℝ (fun t => F (L t)) = fun t => W (fderiv ℝ F (L t)) := by
    funext t
    exact ((hF.differentiable (by norm_num) (L t)).hasFDerivAt.comp t L.hasFDerivAt).fderiv
  have hh := W.hasFDerivAt.comp q
    ((hd.differentiable (by norm_num) (L q)).hasFDerivAt.comp q L.hasFDerivAt)
  rw [he]
  exact congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ => A u v) hh.fderiv

end WeakCoupling.SelfEnergy
