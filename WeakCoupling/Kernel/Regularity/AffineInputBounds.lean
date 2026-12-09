module

public import WeakCoupling.Kernel.Regularity.FrechetBounds
public import WeakCoupling.Kernel.Regularity.AffineCoordinates

/-!
# Bounds after affine momentum substitution

The source and resolvent derivative estimates are transported through the linear momentum combinations in the kernel formulas. The chain rule supplies the corresponding powers of the input-map norm.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance affineFockReal : NormedSpace ℝ Fock.Space := NormedSpace.restrictScalars ℝ ℂ _
local instance affineFockEndGroup : NormedAddCommGroup (Fock.Space →L[ℂ] Fock.Space) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance affineFockEndReal : NormedSpace ℝ (Fock.Space →L[ℂ] Fock.Space) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Fock.Space)).toNormedSpace

private theorem affine_power_bound {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin 3 → ℝ)) (k : ℕ) (hk : k ≤ 3) :
    ‖L‖^k ≤ (1+‖L‖)^3 := by
  interval_cases k <;> norm_num <;>
    nlinarith [norm_nonneg L,sq_nonneg ‖L‖,pow_nonneg (norm_nonneg L) 3]

theorem groundSource_affine_common {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin 3 → ℝ)) : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (k : ℕ) (_hk : k ≤ 3) (x : Fin d → ℝ),
      ‖iteratedFDeriv ℝ k
        (fun y => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm (L y)) he g hg hs) x‖ ≤ C*|g| := by
  obtain ⟨C,hC,hB⟩ := groundSource_iteratedFDeriv_bound
  refine ⟨C*(1+‖L‖)^3,by positivity,?_⟩
  intro g e he hg hs k hk x
  let F := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs
  have hF : ContDiff ℝ 3 F := by
    simpa only [F,Function.comp_def] using!
      (Resolvent.Regularity.groundSourceVector_contDiff g e he hg hs).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hN := iteratedFDeriv_linear_pullback_bound F hF L k hk (C*|g|)
    (fun q => hB g e he hg hs k hk q) x
  have hMul := mul_le_mul_of_nonneg_left (affine_power_bound L k hk)
    (mul_nonneg hC.le (abs_nonneg g))
  exact hN.trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hMul)

theorem extendedResolvent_affine_common {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin 3 → ℝ)) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (e : ℝ) (_hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
      (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (k : ℕ) (_hk : k ≤ 3) (x : Fin d → ℝ),
      ‖iteratedFDeriv ℝ k
        (fun y => Resolvent.Auxiliary.extendedResolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm (L y)) he g hg hs) x‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := extendedResolvent_iteratedFDeriv_bound
  refine ⟨C*(1+‖L‖)^3,by positivity,?_⟩
  intro n e hn he g hg hs k hk x
  let F := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.extendedResolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs
  have hF : ContDiff ℝ 3 F := by
    simpa only [F,Function.comp_def] using!
      (auxiliaryExtendedResolvent_contDiff n e hn he g hg hs).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hN := iteratedFDeriv_linear_pullback_bound F hF L k hk C
    (fun q => hB n e hn he g hg hs k hk q) x
  exact hN.trans (mul_le_mul_of_nonneg_left (affine_power_bound L k hk) hC.le)

end WeakCoupling.Kernel.Regularity
