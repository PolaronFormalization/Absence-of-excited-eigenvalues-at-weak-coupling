module

public import WeakCoupling.Threshold.Operator.KernelSymmetries
public import WeakCoupling.Threshold.Operator.DiagonalSymmetry

/-!
# Bounded Operator

The bounded threshold operator is the sum of its diagonal multiplier and integral-kernel
contribution, with a uniform estimate for its distance from the identity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Threshold.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

/-- The threshold operator on the existing physical one-particle space. -/
def hilbertOperator : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
  diagonalOperator e he g hg hs C hC hquad+
    ((g^2 : ℝ) : ℂ) • integralOperator e he g hg hs P hP

theorem hilbertOperator_ae (f : Fock.OneParticleSpace) :
    hilbertOperator e he g hg hs C hC hquad P hP f =ᵐ[volume]
      (fun q => (diagonalMultiplier e he g hg hs q : ℂ)*f q+
        ((g^2 : ℝ) : ℂ)*(∫ r, kernel e he g hg hs P q r*f r)) := by
  let D := diagonalOperator e he g hg hs C hC hquad
  let K := integralOperator e he g hg hs P hP
  filter_upwards [Lp.coeFn_add (D f) (((g^2 : ℝ) : ℂ) • K f),
    Lp.coeFn_smul ((g^2 : ℝ) : ℂ) (K f),
    diagonalOperator_ae e he g hg hs C hC hquad f,
    integralOperator_ae e he g hg hs P hP f] with q hadd hsmul hd hk
  change (D f+((g^2 : ℝ) : ℂ) • K f) q = _
  rw [hadd,Pi.add_apply,hsmul,Pi.smul_apply,hd,hk]; rfl

theorem hilbertOperator_isSelfAdjoint :
    (hilbertOperator e he g hg hs C hC hquad P hP).adjoint =
      hilbertOperator e he g hg hs C hC hquad P hP := by
  simp only [hilbertOperator,map_add,map_smulₛₗ,Complex.conj_ofReal,
    diagonalOperator_isSelfAdjoint,integralOperator_isSelfAdjoint]

theorem hilbertOperator_conjugation (f : Fock.OneParticleSpace) :
    hilbertOperator e he g hg hs C hC hquad P hP (_root_.Fock.oneParticleConjugation f) =
      _root_.Fock.oneParticleConjugation (hilbertOperator e he g hg hs C hC hquad P hP f) := by
  let J : Fock.OneParticleSpace →L[ℝ] Fock.OneParticleSpace := Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
  let D := diagonalOperator e he g hg hs C hC hquad
  let K := integralOperator e he g hg hs P hP
  have hd : D (J f) = J (D f) := diagonalOperator_conjugation e he g hg hs C hC hquad f
  have hk : K (J f) = J (K f) := integralOperator_conjugation e he g hg hs P hP f
  have hreal (a : ℝ) (u : Fock.OneParticleSpace) :
      _root_.Fock.oneParticleConjugation ((a : ℂ) • u) = (a : ℂ) • _root_.Fock.oneParticleConjugation u := by
    apply Lp.ext
    filter_upwards [_root_.Fock.oneParticleConjugation_ae ((a : ℂ) • u),Lp.coeFn_smul (a : ℂ) u,
      _root_.Fock.oneParticleConjugation_ae u,Lp.coeFn_smul (a : ℂ) (_root_.Fock.oneParticleConjugation u)] with q hc hs hu ht
    rw [hc,hs,Pi.smul_apply,ht,Pi.smul_apply,hu]
    change (starRingEnd ℂ) ((a : ℂ)*u q) = (a : ℂ)*(starRingEnd ℂ) (u q)
    rw [map_mul,Complex.conj_ofReal]
  have hsmul (u : Fock.OneParticleSpace) : J (((g^2 : ℝ) : ℂ) • u) = ((g^2 : ℝ) : ℂ) • J u :=
    hreal (g^2) u
  change D (J f)+((g^2 : ℝ) : ℂ) • K (J f) = J (D f+((g^2 : ℝ) : ℂ) • K f)
  rw [hd,hk,map_add,hsmul]

theorem hilbertOperator_distance_uniform : ∃ CK : ℝ, 0 < CK ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
      (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
      (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ (CD+CK)*g^2 := by
  obtain ⟨CK,hCK,hK⟩ := integralOperator_norm_uniform
  refine ⟨CK,hCK,?_⟩
  intro e he g hg hs CD hCD hquad P hP
  let D := diagonalOperator e he g hg hs CD hCD hquad
  let K := integralOperator e he g hg hs P hP
  have hD : ‖D-1‖ ≤ CD*g^2 := diagonalOperator_sub_id_norm e he g hg hs CD hCD hquad
  have hEq : hilbertOperator e he g hg hs CD hCD hquad P hP-1 =
      (D-1)+((g^2 : ℝ) : ℂ) • K := by
    change (D+((g^2 : ℝ) : ℂ) • K)-1 = _
    abel
  rw [hEq]
  calc
    _ ≤ ‖D-1‖+‖((g^2 : ℝ) : ℂ) • K‖ := norm_add_le _ _
    _ = ‖D-1‖+g^2*‖K‖ := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g)]
    _ ≤ CD*g^2+g^2*CK := add_le_add hD
      (mul_le_mul_of_nonneg_left (hK e he g hg hs P hP) (sq_nonneg g))
    _ = _ := by ring

end WeakCoupling.Threshold.Operator
