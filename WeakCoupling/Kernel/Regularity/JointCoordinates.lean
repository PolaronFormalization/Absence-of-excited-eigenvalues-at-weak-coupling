module

public import WeakCoupling.Kernel.Regularity.JointRegularity
public import WeakCoupling.Analysis.Calculus.MultiIndexBlocks

/-!
# Joint momentum coordinates

The total momentum and two kernel momenta are encoded as nine real coordinates. These coordinates express the kernel inputs on a fixed finite-dimensional parameter space.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

/-- Nine real coordinates, in the source order P, q, r. -/
def coordinateBlock (b : Fin 3) : (Fin 9 → ℝ) →L[ℝ] Fock.Momentum :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj
      (⟨3*b.val+i.val,by omega⟩ : Fin 9)))

def jointCoordinates : (Fin 9 → ℝ) →L[ℝ] Fock.Momentum × (Fock.Momentum × Fock.Momentum) :=
  (coordinateBlock 0).prod ((coordinateBlock 1).prod (coordinateBlock 2))

theorem jointCoordinates_apply (x : Fin 9 → ℝ) :
    jointCoordinates x =
      (coordinateBlock 0 x,(coordinateBlock 1 x,coordinateBlock 2 x)) := rfl

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def jCoordinates (x : Fin 9 → ℝ) : ℂ :=
  Kernel.Construction.thresholdKernelJ e he g hg hs (coordinateBlock 0 x)
    (coordinateBlock 1 x) (coordinateBlock 2 x)

def cCoordinates (x : Fin 9 → ℝ) : ℂ :=
  Kernel.Construction.thresholdKernelC e he g hg hs (coordinateBlock 0 x)
    (coordinateBlock 1 x) (coordinateBlock 2 x)

theorem jCoordinates_contDiff :
    ContDiff ℝ 3 (jCoordinates e he g hg hs) := by
  have h := (j_contDiff e he g hg hs).comp jointCoordinates.contDiff
  simpa only [Function.comp_def,jointCoordinates_apply,jCoordinates] using! h

theorem cCoordinates_contDiffAt (x : Fin 9 → ℝ)
    (hx : ‖coordinateBlock 0 x‖ < 1/3) :
    ContDiffAt ℝ 3 (cCoordinates e he g hg hs) x := by
  have h := (c_contDiffAt e he g hg hs (jointCoordinates x) hx).comp x
    jointCoordinates.contDiff.contDiffAt
  simpa only [Function.comp_def,jointCoordinates_apply,cCoordinates] using! h

theorem cCoordinates_contDiffAt_closedBall (x : Fin 9 → ℝ)
    (hx : ‖coordinateBlock 0 x‖ ≤ 1/4) :
    ContDiffAt ℝ 3 (cCoordinates e he g hg hs) x := by
  apply cCoordinates_contDiffAt e he g hg hs x
  linarith

end WeakCoupling.Kernel.Regularity
