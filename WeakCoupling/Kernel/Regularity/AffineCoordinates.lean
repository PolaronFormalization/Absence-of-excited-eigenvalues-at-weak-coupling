module

public import WeakCoupling.Kernel.Regularity.JointCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Affine momentum inputs

Coordinate projections select the three momenta from a nine-dimensional parameter. Their sums and negatives describe the affine inputs occurring in the kernel formulas.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

/-- Each block is selected from the nine coordinates without scaling. -/
def inputCoordinates (b : Fin 3) : (Fin 9 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj
    (⟨3*b.val+i.val,by omega⟩ : Fin 9))

def sumCoordinates : (Fin 9 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  inputCoordinates 0+inputCoordinates 1+inputCoordinates 2

def negativeCoordinates : (Fin 9 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  -inputCoordinates 0

theorem coordinateBlock_eq (b : Fin 3) (x : Fin 9 → ℝ) :
    coordinateBlock b x = (EuclideanSpace.equiv (Fin 3) ℝ).symm (inputCoordinates b x) := rfl

theorem sumCoordinates_physical (x : Fin 9 → ℝ) :
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (sumCoordinates x) =
      coordinateBlock 0 x+coordinateBlock 1 x+coordinateBlock 2 x := by
  change (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ((inputCoordinates 0 x+inputCoordinates 1 x)+inputCoordinates 2 x) = _
  rw [map_add,map_add]
  rfl

theorem negativeCoordinates_physical (x : Fin 9 → ℝ) :
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (negativeCoordinates x) =
      -coordinateBlock 0 x := by
  change (EuclideanSpace.equiv (Fin 3) ℝ).symm (-inputCoordinates 0 x) = _
  rw [map_neg]
  rfl

/-- The affine chain rule retains exactly one linear-map factor per
ordinary derivative; there are no higher derivatives of these inputs. -/
theorem iteratedFDeriv_linear_pullback_bound {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (Fin 3 → ℝ) → V) (hF : ContDiff ℝ 3 F)
    (L : (Fin d → ℝ) →L[ℝ] (Fin 3 → ℝ)) (k : ℕ) (hk : k ≤ 3)
    (K : ℝ) (hK : ∀ y, ‖iteratedFDeriv ℝ k F y‖ ≤ K) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ k (F ∘ L) x‖ ≤ K*‖L‖^k := by
  rw [L.iteratedFDeriv_comp_right hF x (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    mul_le_mul_of_nonneg_right (hK (L x)) (pow_nonneg (norm_nonneg L) k)

end WeakCoupling.Kernel.Regularity
