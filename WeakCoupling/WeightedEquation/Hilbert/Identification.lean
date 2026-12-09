module

public import WeakCoupling.WeightedEquation.Hilbert.Inverse
public import WeakCoupling.WeightedEquation.Solution.Existence

/-!
# Identification

The weighted solution represents the Hilbert-space inverse response to the threshold
source.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Hilbert

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

/-- The Hilbert vector from the L-infinity solution. -/
def solutionVector : Fock.OneParticleSpace :=
  vector g P hP (WeightedEquation.Solution.eta e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower P hP)
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖
    (WeightedEquation.Solution.eta_bound e he g hg hs hLower P hP)

theorem solutionVector_ae :
    solutionVector e he g hg hs hLower P hP =ᵐ[volume]
      coefficient g P (WeightedEquation.Solution.eta e he g hg hs hLower P hP) :=
  vector_ae _ _ _ _ _ _ _

variable (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)

def Identification : Prop :=
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    (solutionVector e he g hg hs hLower P hP =ᵐ[volume]
      coefficient g P (WeightedEquation.Solution.etaPrime e he g hg hs P hLower hP)) ∧
    Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP
      (solutionVector e he g hg hs hLower P hP) =
        Threshold.Operator.sourceVector e he g hg hs P hP ∧
    solutionVector e he g hg hs hLower P hP =
      Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
        (Threshold.Operator.sourceVector e he g hg hs P hP) ∧
    ∀ q : Fock.Momentum,
      Integrable (fun r => Threshold.Operator.kernel e he g hg hs P q r*
        solutionVector e he g hg hs hLower P hP r) volume ∧
      Integrable (fun r => Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*
        WeightedEquation.Solution.eta e he g hg hs hLower P hP r) volume

theorem identification : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hCD : 0 ≤ CD,
      ∃ hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-
          LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier
        (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      WeightedEquation.Solution.Properties C CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad hLower ∧
      Identification (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower CD hCD hquad := by
  obtain ⟨C,CD,s,hC,hCD,hs,hGround⟩ := WeightedEquation.Solution.exists_solution
  obtain ⟨CK,hCK,hDist⟩ := Threshold.Operator.hilbertOperator_distance_uniform
  obtain ⟨a,ha,haD⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) (CD+CK)
  refine ⟨C,CD,min s a,hC,hCD,lt_min hs ha,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hLower,hRef⟩ := hGround g (hgs.trans_le (min_le_left _ _))
  refine ⟨he,hg,haux,hCD0,hquad,hLower,hRef,?_⟩
  intro P hP
  have hSmall := (hRef P hP).1
  have hgSq : g^2 ≤ |g| := by nlinarith [abs_nonneg g,sq_abs g]
  have hTiny : (CD+CK)*g^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hgSq (add_pos hCD hCK).le).trans
      ((mul_le_mul_of_nonneg_left (hgs.trans_le (min_le_right _ _)).le
        (add_pos hCD hCK).le).trans haD.le)
  have hN := (hDist _ he g hg haux CD hCD0 hquad P hP).trans hTiny
  let eta := WeightedEquation.Solution.eta _ he g hg haux hLower P hP
  have hEta := WeightedEquation.Solution.eta_aestronglyMeasurable _ he g hg haux hLower P hP
  have hBound := WeightedEquation.Solution.eta_bound _ he g hg haux hLower P hP
  have hEq := WeightedEquation.Solution.eta_equation_ae _ he g hg haux hLower P hP CD hCD0 hquad hSmall
  have hM := norm_nonneg (WeightedEquation.Solution.solution _ he g hg haux hLower P hP)
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [solutionVector_ae _ he g hg haux hLower P hP,
      WeightedEquation.Solution.etaPrime_ae _ he g hg haux P hLower hP CD hCD0 hquad hSmall] with q hx hp
    rw [hx]
    unfold coefficient
    rw [hp]
  · exact vector_hilbertOperator _ he g hg haux CD hCD0 hquad P hP
      eta hEta _ hM hBound hEq
  · exact vector_eq_inverse _ he g hg haux CD hCD0 hquad P hP
      eta hEta _ hM hBound hEq hN
  · intro q
    have hRows := vector_kernel_row _ he g hg haux P hP eta hEta _ hM hBound q
    exact ⟨hRows.1,hRows.2.1⟩

end WeakCoupling.WeightedEquation.Hilbert
