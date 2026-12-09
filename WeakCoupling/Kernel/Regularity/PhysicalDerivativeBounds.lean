module

public import WeakCoupling.Kernel.Regularity.CDerivativeBounds
public import WeakCoupling.Kernel.Regularity.JointChart
public import WeakCoupling.Analysis.Calculus.LinearChainRule

/-!
# Kernel derivative bounds in momentum variables

The nine-coordinate estimates are transported to the three physical momenta. The resulting bounds cover every momentum triple in the stated region.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

theorem c_product_iterated_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (k : ℕ) (_hk : k ≤ 3)
      (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum)), ‖t.1‖ ≤ 1/4 →
      ‖iteratedFDeriv ℝ k (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
        Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2) t‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := c_iterated_uniform
  let L := jointCoordinateInverse
  let A := (1+‖L‖)^3
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C*A,by positivity,?_⟩
  intro e he g hg hs k hk t ht
  have hcoverage : jointCoordinates (L t) = t := jointCoordinates_rightInverse t
  have hP : coordinateBlock 0 (L t) = t.1 := congrArg Prod.fst hcoverage
  have hx : ‖coordinateBlock 0 (L t)‖ ≤ 1/4 := by rw [hP]; exact ht
  have hAt : ContDiffAt ℝ k (cCoordinates e he g hg hs) (L t) :=
    (cCoordinates_contDiffAt_closedBall e he g hg hs (L t) hx).of_le (by exact_mod_cast hk)
  have hN := Analysis.Calculus.iteratedFDeriv_comp_linear_norm_le_at L (cCoordinates e he g hg hs) k t hAt
  have hpow : ‖L‖^k ≤ A := by
    dsimp [A]
    interval_cases k <;> norm_num <;>
      nlinarith [norm_nonneg L,sq_nonneg ‖L‖,pow_nonneg (norm_nonneg L) 3]
  have hN' : ‖iteratedFDeriv ℝ k ((cCoordinates e he g hg hs) ∘ L) t‖ ≤ C*A :=
    hN.trans (mul_le_mul (hB e he g hg hs k hk (L t) hx) hpow
      (pow_nonneg (norm_nonneg L) k) hC.le)
  have hfun : (cCoordinates e he g hg hs) ∘ L =
      (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2) := by
    funext u
    have h := congrArg (fun z : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      Kernel.Construction.thresholdKernelC e he g hg hs z.1 z.2.1 z.2.2) (jointCoordinates_rightInverse u)
    simpa only [Function.comp_def,cCoordinates,jointCoordinates_apply,L] using! h
  simpa only [hfun] using! hN'

/-- Explicit coverage of every momentum triple by the canonical
nine-coordinate derivative endpoint. -/
theorem c_physical_multiPartial_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (alpha : Fin 9 → ℕ)
      (_ha : (∑ i,alpha i) ≤ 3) (P q r : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ‖Analysis.Calculus.coordinateMultiPartial alpha (cCoordinates e he g hg hs)
        (coordinatesFor P q r)‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := c_multiPartial_uniform
  refine ⟨C,hC,?_⟩
  intro e he g hg hs alpha ha P q r hP
  apply hB e he g hg hs alpha ha
  have h := congrArg Prod.fst (jointCoordinates_coordinatesFor P q r)
  change coordinateBlock 0 (coordinatesFor P q r) = P at h
  rw [h]
  exact hP

end WeakCoupling.Kernel.Regularity
