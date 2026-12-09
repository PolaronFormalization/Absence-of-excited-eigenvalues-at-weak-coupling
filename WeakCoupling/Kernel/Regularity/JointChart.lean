module

public import WeakCoupling.Kernel.Regularity.AffineCoordinates
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coordinates for three momenta

Three momentum vectors are identified with nine real coordinates. The coordinate map and its inverse are bounded linear maps, so derivative norms can be transported between the two descriptions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

/-- Flattening only reindexes the three coordinate blocks. -/
def flattenCoordinates (T : Fin 3 → Fin 3 → ℝ) : Fin 9 → ℝ :=
  fun j => T ((finProdFinEquiv (m := 3) (n := 3)).symm j).1 ((finProdFinEquiv (m := 3) (n := 3)).symm j).2

theorem inputCoordinates_flatten (T : Fin 3 → Fin 3 → ℝ) (b : Fin 3) :
    inputCoordinates b (flattenCoordinates T) = T b := by
  funext i
  have hj : (⟨3*b.val+i.val,by omega⟩ : Fin 9) = (finProdFinEquiv (m := 3) (n := 3)) (b,i) := by
    apply Fin.ext
    change 3*b.val+i.val = i.val+3*b.val
    omega
  change flattenCoordinates T (⟨3*b.val+i.val,by omega⟩ : Fin 9) = T b i
  rw [hj]
  simp only [flattenCoordinates,Equiv.symm_apply_apply]

theorem coordinateBlock_flatten (T : Fin 3 → Fin 3 → ℝ) (b : Fin 3) :
    coordinateBlock b (flattenCoordinates T) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (T b) := by
  rw [coordinateBlock_eq,inputCoordinates_flatten]

def coordinatesFor (P q r : Fock.Momentum) : Fin 9 → ℝ :=
  flattenCoordinates ![(EuclideanSpace.equiv (Fin 3) ℝ) P,
    (EuclideanSpace.equiv (Fin 3) ℝ) q,(EuclideanSpace.equiv (Fin 3) ℝ) r]

def jointBlock (b : Fin 3) : (Fock.Momentum × (Fock.Momentum × Fock.Momentum)) →L[ℝ] Fock.Momentum :=
  ![ContinuousLinearMap.fst ℝ Fock.Momentum (Fock.Momentum × Fock.Momentum),
    (ContinuousLinearMap.fst ℝ Fock.Momentum Fock.Momentum).comp
      (ContinuousLinearMap.snd ℝ Fock.Momentum (Fock.Momentum × Fock.Momentum)),
    (ContinuousLinearMap.snd ℝ Fock.Momentum Fock.Momentum).comp
      (ContinuousLinearMap.snd ℝ Fock.Momentum (Fock.Momentum × Fock.Momentum))] b

/-- The inverse chart is a bounded real-linear map on the 
momentum triple, so derivative norms can also be transported back. -/
def jointCoordinateInverse : (Fock.Momentum × (Fock.Momentum × Fock.Momentum)) →L[ℝ] (Fin 9 → ℝ) :=
  ContinuousLinearMap.pi (fun j =>
    (ContinuousLinearMap.proj ((finProdFinEquiv (m := 3) (n := 3)).symm j).2).comp
      (((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp
        (jointBlock ((finProdFinEquiv (m := 3) (n := 3)).symm j).1)))

theorem jointCoordinateInverse_apply (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum)) :
    jointCoordinateInverse t = coordinatesFor t.1 t.2.1 t.2.2 := by
  funext j
  change (EuclideanSpace.equiv (Fin 3) ℝ)
      (jointBlock ((finProdFinEquiv (m := 3) (n := 3)).symm j).1 t) ((finProdFinEquiv (m := 3) (n := 3)).symm j).2 =
    ![(EuclideanSpace.equiv (Fin 3) ℝ) t.1,
      (EuclideanSpace.equiv (Fin 3) ℝ) t.2.1,
      (EuclideanSpace.equiv (Fin 3) ℝ) t.2.2]
        ((finProdFinEquiv (m := 3) (n := 3)).symm j).1 ((finProdFinEquiv (m := 3) (n := 3)).symm j).2
  generalize ((finProdFinEquiv (m := 3) (n := 3)).symm j).1 = b
  fin_cases b <;> rfl

theorem jointCoordinates_coordinatesFor (P q r : Fock.Momentum) :
    jointCoordinates (coordinatesFor P q r) = (P,(q,r)) := by
  simp [coordinatesFor,jointCoordinates_apply,coordinateBlock_flatten]

theorem jointCoordinates_surjective : Function.Surjective jointCoordinates := by
  rintro ⟨P,q,r⟩
  exact ⟨coordinatesFor P q r,jointCoordinates_coordinatesFor P q r⟩

theorem jointCoordinates_rightInverse :
    Function.RightInverse jointCoordinateInverse jointCoordinates := by
  rintro ⟨P,q,r⟩
  rw [jointCoordinateInverse_apply,jointCoordinates_coordinatesFor]

end WeakCoupling.Kernel.Regularity
