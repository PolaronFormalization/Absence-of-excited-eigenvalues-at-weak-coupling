module

public import WeakCoupling.Feshbach.SchurForm

/-!
# Schur Selfadjoint

Hermitian representatives of the one-phonon Schur form.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

theorem highInverse_isSelfAdjoint :
    (highInverse g e eps P hg heLower he heps hsmall).adjoint =
      highInverse g e eps P hg heLower he heps hsmall := by
  apply Analysis.Operators.inverse_isSelfAdjoint (highOperator g P (e+1-eps))
    (highInverse g e eps P hg heLower he heps hsmall)
    (highOperator_isSelfAdjoint g P _)
  · apply ContinuousLinearMap.ext
    intro u
    exact highInverse_left_apply g e eps P hg heLower he heps hsmall u
  · apply ContinuousLinearMap.ext
    intro u
    exact highInverse_right_apply g e eps P hg heLower he heps hsmall u

theorem correction_isSelfAdjoint :
    (correction g e eps P hg heLower he heps hsmall).adjoint =
      correction g e eps P hg heLower he heps hsmall := by
  simp only [correction,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,highInverse_isSelfAdjoint]
  exact ContinuousLinearMap.comp_assoc _ _ _

theorem isSelfAdjoint
    (hd : 1/2 ≤ vacuumDenominator e eps P) :
    (operator g e eps P hg heLower he heps hsmall hd).adjoint =
      operator g e eps P hg heLower he heps hsmall hd := by
  simp only [operator,map_add,map_sub,map_smulₛₗ,
    ContinuousLinearMap.adjoint_one,Complex.conj_ofReal,
    correction_isSelfAdjoint,massOperator,sourceOperator,
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

end WeakCoupling.Feshbach
