module

public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.Complex.Basic

/-!
# Restricting conjugate-linear maps to real scalars

A continuous conjugate-linear map between complex topological vector spaces defines a continuous real-linear map. The construction preserves its pointwise action.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Analysis.RealOperators

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℂ A] [Module ℂ B] [Module ℝ A] [Module ℝ B]
    [TopologicalSpace A] [TopologicalSpace B]
    [ContinuousSMul ℝ A] [ContinuousSMul ℝ B] [T2Space B]

def conjugateLinearRealTopology (f : A →L⋆[ℂ] B) : A →L[ℝ] B :=
  ({ toFun := f
     map_zero' := map_zero f
     map_add' := fun x y => map_add f x y } : A →+ B).toRealLinearMap f.continuous

@[simp] theorem conjugateLinearRealTopology_apply (f : A →L⋆[ℂ] B) (x : A) :
    conjugateLinearRealTopology f x = f x := rfl
end WeakCoupling.Analysis.RealOperators
