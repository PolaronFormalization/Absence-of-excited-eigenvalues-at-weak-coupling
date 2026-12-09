module

public import WeakCoupling.WeightedEquation.Hilbert.Identification
public import WeakCoupling.Threshold.Form.RadialCancellation

/-!
# Definitions

The three scalar inverse responses used in the positivity criterion are defined from the
bounded threshold inverse and its source vectors. Reality follows from self-adjointness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.WeightedEquation.Estimates

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

/-- N is defined at every momentum, including zero. -/
def n : ℝ :=
  (⟪Threshold.Operator.sourceVector e he g hg hs P hP,
    Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
      (Threshold.Operator.sourceVector e he g hg hs P hP)⟫_ℂ).re

/-- The Hilbert source t is used only at a nonzero momentum. -/
def u (hP0 : P ≠ 0) : ℂ :=
  ⟪Threshold.Operator.sourceVector e he g hg hs P hP,
    Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
      (Threshold.Form.translatedHilbertSource g P hP0)⟫_ℂ

def t (hP0 : P ≠ 0) : ℝ :=
  (⟪Threshold.Form.translatedHilbertSource g P hP0,
    Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
      (Threshold.Form.translatedHilbertSource g P hP0)⟫_ℂ).re

/-- A self-adjoint inverse has real diagonal pairings. -/
theorem inner_ofReal_of_isSelfAdjoint (R : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace)
    (hR : R.adjoint = R) (v : Fock.OneParticleSpace) :
    ((⟪v,R v⟫_ℂ).re : ℂ) = ⟪v,R v⟫_ℂ := by
  have hs : ⟪R v,v⟫_ℂ = ⟪v,R v⟫_ℂ := by
    simpa only [hR] using R.adjoint_inner_left v v
  have hi := congrArg Complex.im hs
  have hc := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) v (R v))
  simp only [Complex.conj_im] at hc
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im]
    linarith

variable (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2)

include hN in
theorem n_ofReal :
    (n e he g hg hs CD hCD hquad P hP : ℂ) =
      ⟪Threshold.Operator.sourceVector e he g hg hs P hP,
        Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
          (Threshold.Operator.sourceVector e he g hg hs P hP)⟫_ℂ :=
  inner_ofReal_of_isSelfAdjoint _
    (Threshold.Operator.hilbertInverse_isSelfAdjoint e he g hg hs CD hCD hquad P hP hN) _

include hN in
theorem t_ofReal (hP0 : P ≠ 0) :
    (t e he g hg hs CD hCD hquad P hP hP0 : ℂ) =
      ⟪Threshold.Form.translatedHilbertSource g P hP0,
        Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
          (Threshold.Form.translatedHilbertSource g P hP0)⟫_ℂ :=
  inner_ofReal_of_isSelfAdjoint _
    (Threshold.Operator.hilbertInverse_isSelfAdjoint e he g hg hs CD hCD hquad P hP hN) _

end WeakCoupling.WeightedEquation.Estimates
