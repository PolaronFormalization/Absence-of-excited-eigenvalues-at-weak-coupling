module

public import WeakCoupling.Feshbach.PhysicalInverse

/-!
# Inverse Order

Positivity and variational inverse-order bounds on high-sector energy-dual sources.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

variable (g e : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

include hg heLower he hsmall in
theorem highOperator_nonnegative (eps : ℝ) (heps : 0 ≤ eps)
    (u : Hamiltonian.HighEnergySpace P 2) :
    0 ≤ (⟪u,highOperator g P (e+1-eps) u⟫_ℂ).re := by
  let d := highCoercivity g e eps P hg heLower he heps hsmall
  exact (mul_nonneg d.positive.le (sq_nonneg ‖u‖)).trans (d.bound u)

theorem highInverse_nonnegative (eps : ℝ) (heps : 0 ≤ eps)
    (z : Hamiltonian.HighEnergySpace P 2) :
    0 ≤ (⟪z,highInverse g e eps P hg heLower he heps hsmall z⟫_ℂ).re :=
  Analysis.Operators.inverse_nonnegative _ _ (highOperator_isSelfAdjoint g P (e+1-eps))
    (highInverse_right_apply g e eps P hg heLower he heps hsmall)
    (highOperator_nonnegative g e P hg heLower he hsmall eps heps) z

theorem highInverse_decreasing (eps1 eps2 : ℝ)
    (h1 : 0 ≤ eps1) (h12 : eps1 ≤ eps2) (z : Hamiltonian.HighEnergySpace P 2) :
    (⟪z,highInverse g e eps2 P hg heLower he (h1.trans h12) hsmall z⟫_ℂ).re ≤
      (⟪z,highInverse g e eps1 P hg heLower he h1 hsmall z⟫_ℂ).re := by
  apply Analysis.Operators.inverse_order (highOperator g P (e+1-eps1))
    (highOperator g P (e+1-eps2))
    (highInverse g e eps1 P hg heLower he h1 hsmall)
    (highInverse g e eps2 P hg heLower he (h1.trans h12) hsmall)
    (highOperator_isSelfAdjoint g P _) (highOperator_isSelfAdjoint g P _)
    (highInverse_right_apply g e eps1 P hg heLower he h1 hsmall)
    (highInverse_right_apply g e eps2 P hg heLower he (h1.trans h12) hsmall)
    (highOperator_nonnegative g e P hg heLower he hsmall eps1 h1)
    (highOperator_nonnegative g e P hg heLower he hsmall eps2 (h1.trans h12))
  intro u
  change (⟪u,Analysis.Forms.sourceOperator (highBase g P) (Hamiltonian.highEnergyEmbedding P 2)
      (e+1-eps1) u⟫_ℂ).re ≤
    (⟪u,Analysis.Forms.sourceOperator (highBase g P) (Hamiltonian.highEnergyEmbedding P 2)
      (e+1-eps2) u⟫_ℂ).re
  rw [Analysis.Forms.sourceOperator_quadratic,Analysis.Forms.sourceOperator_quadratic]
  have hm := mul_le_mul_of_nonneg_right h12 (sq_nonneg ‖Hamiltonian.highEnergyEmbedding P 2 u‖)
  nlinarith

theorem highResolvent_nonnegative (eps : ℝ) (heps : 0 ≤ eps)
    (f : Hamiltonian.HighSectorSpace 2) :
    0 ≤ (⟪f,highResolvent g e eps P hg heLower he heps hsmall f⟫_ℂ).re := by
  change 0 ≤ (⟪f,Hamiltonian.highEnergyEmbedding P 2
    (highInverse g e eps P hg heLower he heps hsmall
      ((Hamiltonian.highEnergyEmbedding P 2).adjoint f))⟫_ℂ).re
  rw [← (Hamiltonian.highEnergyEmbedding P 2).adjoint_inner_left]
  exact highInverse_nonnegative g e P hg heLower he hsmall eps heps _

end WeakCoupling.Feshbach
