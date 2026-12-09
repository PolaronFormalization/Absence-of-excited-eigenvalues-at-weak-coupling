module

public import WeakCoupling.Analysis.FiniteDifferences.RectangleJets
public import WeakCoupling.Analysis.Calculus.AffineChainRule

/-!
# Rectangle Slices

The momentum gain is in the full qr jets, through order two. Finite-difference
estimates from bounds on selected derivatives, including quadratic vanishing for even
functions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Analysis.FiniteDifferences

def rectangularQRInclusion : (Fock.Momentum × Fock.Momentum) →L[ℝ] Fock.Momentum × (Fock.Momentum × Fock.Momentum) :=
  (0 : (Fock.Momentum × Fock.Momentum) →L[ℝ] Fock.Momentum).prod
    (ContinuousLinearMap.id ℝ (Fock.Momentum × Fock.Momentum))

theorem rectangularQR_affine (P : Fock.Momentum) (qr : Fock.Momentum × Fock.Momentum) :
    (P,((0 : Fock.Momentum),0))+rectangularQRInclusion qr = (P,qr) := by
  apply Prod.ext
  · change P+0=P; exact add_zero P
  · change (0 : Fock.Momentum × Fock.Momentum)+qr=qr; exact zero_add qr

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def rectangularMomentumDifference
    (F : (Fock.Momentum × (Fock.Momentum × Fock.Momentum)) → V) (P : Fock.Momentum)
    (qr : Fock.Momentum × Fock.Momentum) : V := F (P,qr)-F (0,qr)

theorem rectangularMomentumDifference_contDiff
    (F : (Fock.Momentum × (Fock.Momentum × Fock.Momentum)) → V)
    (hF : ∀ t ∈ rectangularMomentumSlab, ContDiffAt ℝ 3 F t)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    ContDiff ℝ 3 (rectangularMomentumDifference F P) := by
  rw [contDiff_iff_contDiffAt]
  intro qr
  have hs (R : Fock.Momentum) (hR : ‖R‖ ≤ 1/4) :
      ContDiffAt ℝ 3 (fun z : Fock.Momentum × Fock.Momentum => F (R,z)) qr := by
    have h := (hF (R,qr) hR).comp qr
      ((contDiffAt_const : ContDiffAt ℝ 3 (fun _ : Fock.Momentum × Fock.Momentum => R) qr).prodMk contDiffAt_id)
    exact h
  exact (hs P hP).sub (hs 0 (by norm_num))

/-- The momentum gain is preserved in the full qr jets, through order two. -/
theorem rectangularMomentumDifference_iterated_bound
    (F : (Fock.Momentum × (Fock.Momentum × Fock.Momentum)) → V) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t ∈ rectangularMomentumSlab, ContDiffAt ℝ 3 F t)
    (hB : ∀ k ≤ 3, ∀ t ∈ rectangularMomentumSlab, ‖iteratedFDeriv ℝ k F t‖ ≤ M)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (n : ℕ) (hn : n ≤ 2)
    (qr : Fock.Momentum × Fock.Momentum) :
    ‖iteratedFDeriv ℝ n (rectangularMomentumDifference F P) qr‖ ≤
      (1+‖rectangularQRInclusion‖)^2*M*‖P‖ := by
  let L := rectangularQRInclusion
  have hc (R : Fock.Momentum) (hR : ‖R‖ ≤ 1/4) :
      ContDiffAt ℝ n (fun z : Fock.Momentum × Fock.Momentum => F (R,z)) qr :=
    ((hF (R,qr) hR).of_le (by exact_mod_cast (show n ≤ 3 by omega))).comp qr
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd := iteratedFDeriv_sub_apply (hc P hP) (hc 0 (by norm_num))
  have hchain (R : Fock.Momentum) (hR : ‖R‖ ≤ 1/4) :
      iteratedFDeriv ℝ n (fun z : Fock.Momentum × Fock.Momentum => F (R,z)) qr =
        (iteratedFDeriv ℝ n F (R,qr)).compContinuousLinearMap (fun _ => L) := by
    have h := Analysis.Calculus.iteratedFDeriv_comp_affine_at (R,((0 : Fock.Momentum),0)) L F n qr
      (by rw [rectangularQR_affine]; exact (hF (R,qr) hR).of_le (by exact_mod_cast (show n ≤ 3 by omega)))
    simpa only [L,rectangularQR_affine] using h
  change iteratedFDeriv ℝ n (rectangularMomentumDifference F P) qr = _ at hd
  rw [hchain P hP,hchain 0 (by norm_num)] at hd
  have heq : iteratedFDeriv ℝ n (rectangularMomentumDifference F P) qr =
      (iteratedFDeriv ℝ n F (P,qr)-iteratedFDeriv ℝ n F (0,qr)).compContinuousLinearMap (fun _ => L) := by
    rw [hd]
    ext u
    rfl
  rw [heq]
  have hN := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n F (P,qr)-iteratedFDeriv ℝ n F (0,qr)) (fun _ : Fin n => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hN
  have hJ := norm_rectangularMomentum_jet_sub F M hF hB n hn P qr.1 qr.2 hP
  have hp : ‖L‖^n ≤ (1+‖L‖)^2 := by
    interval_cases n <;> (try simp only [pow_zero,pow_one]) <;>
      nlinarith [norm_nonneg L,sq_nonneg ‖L‖]
  exact hN.trans (by
    have h := mul_le_mul hJ hp (pow_nonneg (norm_nonneg L) n)
      (mul_nonneg hM (norm_nonneg P))
    simpa only [L,mul_assoc,mul_comm,mul_left_comm] using h)

end WeakCoupling.Analysis.FiniteDifferences
