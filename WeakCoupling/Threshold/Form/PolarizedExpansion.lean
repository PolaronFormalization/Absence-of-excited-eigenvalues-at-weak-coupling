module

public import WeakCoupling.Threshold.Form.DiagonalExpansion

/-!
# Mixed Identity

Direct mixed decomposition from the absolutely integrable kernel pieces. Polarization
and continuity of the threshold form decomposition.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

/-- Direct mixed decomposition from the absolutely integrable kernel pieces. -/
theorem polarized_decomposition (f h : Energy.OneParticleSpace 0) :
    Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic P hP f h =
      ⟪radialMap f,Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP (radialMap h)⟫_ℂ+
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g P f)*Energy.translatedLinearSource g P h+
      (starRingEnd ℂ) (Energy.translatedLinearSource g P f)*
        ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap h⟫_ℂ+
      ⟪radialMap f,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ*Energy.translatedLinearSource g P h := by
  let u := radialMap f
  let v := radialMap h
  let b := Threshold.Operator.sourceVector e he g hg hs P hP
  let Lf := Energy.translatedLinearSource g P f
  let Lh := Energy.translatedLinearSource g P h
  let D := Threshold.Operator.diagonalOperator e he g hg hs CD hCD hquad
  let K := Threshold.Operator.integralOperator e he g hg hs P hP
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP
  have hPT := Kernel.Construction.translatedThresholdForm_kernel_formula e he g hg hs hquarter heLower hquadratic P hP f h
  have hDiag := radialDiagonal_inner_integral e he g hg hs CD hCD hquad f h
  have hKernel := kernel_integral_expansion e he g hg hs P hP f h
  have hB : ⟪u,B v⟫_ℂ = ⟪u,D v⟫_ℂ+((g^2 : ℝ) : ℂ)*⟪u,K v⟫_ℂ := by
    change ⟪u,(D+((g^2 : ℝ) : ℂ) • K) v⟫_ℂ = _
    simp only [add_apply,smul_apply,inner_add_right,inner_smul_right]
  have h := hPT.2.2.trans (congrArg₂ (fun a b : ℂ => a+b) hDiag.2.symm hKernel.2)
  calc
    _ = ⟪u,D v⟫_ℂ+((Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) Lf*Lh+
        ⟪u,b⟫_ℂ*Lh+(starRingEnd ℂ) Lf*⟪b,v⟫_ℂ+((g^2 : ℝ) : ℂ)*⟪u,K v⟫_ℂ) := h
    _ = (⟪u,D v⟫_ℂ+((g^2 : ℝ) : ℂ)*⟪u,K v⟫_ℂ)+
        (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) Lf*Lh+
        (starRingEnd ℂ) Lf*⟪b,v⟫_ℂ+⟪u,b⟫_ℂ*Lh := by ring
    _ = _ := congrArg (fun z : ℂ => z+
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) Lf*Lh+
      (starRingEnd ℂ) Lf*⟪b,v⟫_ℂ+⟪u,b⟫_ℂ*Lh) hB.symm

end WeakCoupling.Threshold.Form
