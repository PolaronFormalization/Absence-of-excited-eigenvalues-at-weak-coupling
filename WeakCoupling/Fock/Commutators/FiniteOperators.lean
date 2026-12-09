module

public import WeakCoupling.Fock.SmearedFields
public import WeakCoupling.Analysis.Fields.WeakEquations
public import WeakCoupling.Fock.Kernel.PullThrough

/-!
# Bounded particle cutoffs for field commutators

Finite particle cutoffs admit bounded lifts into the number form space. Composing these
lifts with creation and annihilation gives bounded operators for proving the field
commutation identities.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem fockField_ext_of_contractions
    (u v : Lp Fock.Space 2 (volume : Measure Fock.Momentum))
    (h : ∀ f : Fock.OneParticleSpace, Analysis.L2.contraction volume f u = Analysis.L2.contraction volume f v) : u = v := by
  apply sub_eq_zero.mp
  apply Analysis.Fields.residual_zero_of_dense_scalar_tests volume (u-v) ⊤
  · simp
  · intro w _ f
    rw [Analysis.Fields.residual_test_eq_contraction_inner, map_sub, h f, sub_self, inner_zero_right]

def finiteNumberLift : Analysis.HilbertSum.finiteSectorDomain Fock.Sector →ₗ[ℂ] Fock.NumberFormSpace :=
  Fock.numberFormGraph.product.comp (Submodule.inclusion
    (Analysis.HilbertSum.finiteSectorDomain_le Fock.Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))))

theorem finiteNumberLift_embedding (u : Analysis.HilbertSum.finiteSectorDomain Fock.Sector) :
    Fock.numberFormEmbedding (finiteNumberLift u) = (u : Fock.Space) :=
  Fock.numberFormGraph.embedding_product _

def finiteRootSector (M : ℕ) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  if n ≤ M then (Real.sqrt ((n : ℝ)+1) : ℂ) • ContinuousLinearMap.id ℂ (Fock.Sector n) else 0

theorem finiteRootSector_norm (M n : ℕ) : ‖finiteRootSector M n‖ ≤ Real.sqrt ((M : ℝ)+1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  unfold finiteRootSector
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    change ‖(Real.sqrt ((n : ℝ)+1) : ℂ) • u‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.sqrt_le_sqrt
    have hcast : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
    exact add_le_add hcast (le_refl (1 : ℝ))
  · simp only [ite_eq_right hn, zero_apply, norm_zero]
    positivity

/-- Bounded lift of the particle cutoff to number coordinates. -/
def finiteRootLift (M : ℕ) : Fock.Space →L[ℂ] Fock.NumberFormSpace :=
  lp.diagonalMap (finiteRootSector M) (Real.sqrt_nonneg _) (finiteRootSector_norm M)

theorem finiteRootLift_embedding (M : ℕ) (u : Fock.Space) :
    Fock.numberFormEmbedding (finiteRootLift M u) = _root_.Fock.cutoff M u := by
  apply lp.ext
  funext n
  rw [Fock.numberFormEmbedding_sqrt_apply]
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • finiteRootSector M n (u n) = _
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • finiteRootSector M n (u n) =
    lp.truncation Fock.Sector M u n
  rw [lp.truncation_apply]
  unfold finiteRootSector
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn, ite_eq_left hn]
    change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) •
      ((Real.sqrt ((n : ℝ)+1) : ℂ) • u n) = u n
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
      Complex.ofReal_one, one_smul]
  · rw [ite_eq_right hn, ite_eq_right hn]
    simp only [zero_apply, smul_zero]

def finiteCreationMap (M : ℕ) (f : Fock.OneParticleSpace) : Fock.Space →L[ℂ] Fock.Space :=
  (Fock.Field.creationRestriction f).comp (finiteRootLift M)

def finiteAnnihilationMap (M : ℕ) (f : Fock.OneParticleSpace) : Fock.Space →L[ℂ] Fock.Space :=
  (Fock.Field.annihilationRestriction f).comp (finiteRootLift M)

end WeakCoupling.Fock.Commutators
