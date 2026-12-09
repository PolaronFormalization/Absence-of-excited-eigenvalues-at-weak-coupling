module

public import WeakCoupling.Threshold.Operator.Inverse

/-!
# Threshold — Operator — Construction

Bounded one-particle operators associated with the threshold kernel and the inverse of
their coercive diagonal part.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Operator

def Bounds (C CD e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) : Prop :=
  ‖integralOperator e he g hg hs P hP‖ ≤ C ∧
  ‖sourceVector e he g hg hs P hP‖ ≤ C*|g| ∧
  (∀ f : Fock.OneParticleSpace, integralOperator e he g hg hs P hP f =ᵐ[volume]
    (fun q => ∫ r, kernel e he g hg hs P q r*f r)) ∧
  (sourceVector e he g hg hs P hP =ᵐ[volume] sourceCoefficient e he g hg hs P) ∧
  (integralOperator e he g hg hs P hP).adjoint = integralOperator e he g hg hs P hP ∧
  (∀ f : Fock.OneParticleSpace, integralOperator e he g hg hs P hP (_root_.Fock.oneParticleConjugation f) =
    _root_.Fock.oneParticleConjugation (integralOperator e he g hg hs P hP f)) ∧
  _root_.Fock.oneParticleConjugation (sourceVector e he g hg hs P hP) = sourceVector e he g hg hs P hP ∧
  (hilbertOperator e he g hg hs CD hCD hquad P hP).adjoint = hilbertOperator e he g hg hs CD hCD hquad P hP ∧
  (∀ f : Fock.OneParticleSpace, hilbertOperator e he g hg hs CD hCD hquad P hP (_root_.Fock.oneParticleConjugation f) =
    _root_.Fock.oneParticleConjugation (hilbertOperator e he g hg hs CD hCD hquad P hP f)) ∧
  (∀ f : Fock.OneParticleSpace, hilbertOperator e he g hg hs CD hCD hquad P hP f =ᵐ[volume]
    (fun q => (diagonalMultiplier e he g hg hs q : ℂ)*f q+
      ((g^2 : ℝ) : ℂ)*(∫ r, kernel e he g hg hs P q r*f r))) ∧
  ‖hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ C*g^2 ∧
  (∀ f : Fock.OneParticleSpace, ‖f‖^2/2 ≤ (⟪f,hilbertOperator e he g hg hs CD hCD hquad P hP f⟫_ℂ).re) ∧
  hilbertInverse e he g hg hs CD hCD hquad P hP * hilbertOperator e he g hg hs CD hCD hquad P hP = 1 ∧
  hilbertOperator e he g hg hs CD hCD hquad P hP * hilbertInverse e he g hg hs CD hCD hquad P hP = 1 ∧
  ‖hilbertInverse e he g hg hs CD hCD hquad P hP‖ ≤ 2 ∧
  (hilbertInverse e he g hg hs CD hCD hquad P hP).adjoint = hilbertInverse e he g hg hs CD hCD hquad P hP ∧
  ∀ f : Fock.OneParticleSpace, hilbertInverse e he g hg hs CD hCD hquad P hP (_root_.Fock.oneParticleConjugation f) =
    _root_.Fock.oneParticleConjugation (hilbertInverse e he g hg hs CD hCD hquad P hP f)

def Estimates (C CD e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2) : Prop :=
  diagonalMultiplier e he g hg hs 0 = 1 ∧
  Measurable (diagonalMultiplier e he g hg hs) ∧
  Function.Even (diagonalMultiplier e he g hg hs) ∧
  (∀ q : Fock.Momentum, |diagonalMultiplier e he g hg hs q-1| ≤ C*g^2) ∧
  (∀ q : Fock.Momentum, 3/4 ≤ diagonalMultiplier e he g hg hs q) ∧
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4), Bounds C CD e he g hg hs hCD hquad P hP

theorem bounds : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hCD : 0 ≤ CD,
      ∃ hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤
          CD*g^2*‖q‖^2,
      Estimates C CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad := by
  obtain ⟨CK,hCK,hK⟩ := integralOperator_norm_uniform
  obtain ⟨CB,hCB,hB⟩ := sourceVector_norm_uniform
  obtain ⟨CD,CT,s,hCD,hCT,hs,hGround⟩ := ground_smallness
  let C := CK+CB+CT+CD+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hKC : CK ≤ C := by dsimp [C]; linarith
  have hBC : CB ≤ C := by dsimp [C]; linarith
  have hTC : CT ≤ C := by dsimp [C]; linarith
  have hDCC : CD ≤ C := by dsimp [C]; linarith
  refine ⟨C,CD,s,hC,hCD,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hControl,hM⟩ := hGround g hgs
  refine ⟨he,hg,haux,hCD0,hquad,diagonalMultiplier_zero _ he g hg haux,?_,?_,?_,hM,?_⟩
  · exact diagonalMultiplier_measurable _ he g hg haux
  · exact diagonalMultiplier_even _ he g hg haux
  · intro q
    exact (diagonalMultiplier_sub_one_bound _ he g hg haux CD hCD0 hquad q).trans
      (mul_le_mul_of_nonneg_right hDCC (sq_nonneg g))
  · intro P hP
    have hN := (hControl P hP).2
    have hI := hilbertInverse_spec _ he g hg haux CD hCD0 hquad P hP hN
    refine ⟨(hK _ he g hg haux P hP).trans hKC,
      (hB _ he g hg haux P hP).trans (mul_le_mul_of_nonneg_right hBC (abs_nonneg g)),
      integralOperator_ae _ he g hg haux P hP,sourceVector_ae _ he g hg haux P hP,
      integralOperator_isSelfAdjoint _ he g hg haux P hP,integralOperator_conjugation _ he g hg haux P hP,
      sourceVector_real _ he g hg haux P hP,hilbertOperator_isSelfAdjoint _ he g hg haux CD hCD0 hquad P hP,
      hilbertOperator_conjugation _ he g hg haux CD hCD0 hquad P hP,
      hilbertOperator_ae _ he g hg haux CD hCD0 hquad P hP,
      ((hControl P hP).1).trans (mul_le_mul_of_nonneg_right hTC (sq_nonneg g)),
      hilbertOperator_quadratic_lower _ he g hg haux CD hCD0 hquad P hP hN,
      hI.1,hI.2.1,hI.2.2,hilbertInverse_isSelfAdjoint _ he g hg haux CD hCD0 hquad P hP hN,
      hilbertInverse_conjugation _ he g hg haux CD hCD0 hquad P hP hN⟩

end WeakCoupling.Threshold.Operator
