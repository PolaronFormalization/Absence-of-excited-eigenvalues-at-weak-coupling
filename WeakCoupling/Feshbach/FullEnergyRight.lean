module

public import WeakCoupling.Feshbach.BlockForm
public import WeakCoupling.Feshbach.BlockOneRow

/-!
# Full Energy Right

The block solution satisfies the full original energy equation.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 < eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hd0 : 1/2 ≤ vacuumDenominator e 0 P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)
    (hzero : ∀ f : Energy.OneParticleSpace P,
      0 ≤ (inner ℂ f (operator g e 0 P hg heLower he (le_refl 0) hsmall hd0 f)).re)

theorem energyInverse_right_apply (q : EnergySpace P) :
    GroundState.vacuumEnergyOperator g P (e+1-eps) (energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero q) = q := by
  let c := solveVacuum g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
  let f := solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
  let z := solveHigh g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
  have hj : energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero q = energyJoin P c f z := rfl
  rw [hj]
  apply blockForm_test_ext
  · rw [blockForm_vacuum_row]
    have hcoef : ((‖P‖^2-(e+1-eps) : ℝ) : ℂ) = -((vacuumDenominator e eps P : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]
      congr 1
      unfold vacuumDenominator
      ring
    have hv := solveVacuum_equation g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
    change -((vacuumDenominator e eps P : ℝ) : ℂ)*c + sourceLinear g P f =
      (vacuumEnergyInclusion P).adjoint q at hv
    have hload : (vacuumEnergyInclusion P).adjoint q = ⟪Interaction.vacuumEnergyLift P,q⟫_ℂ := by
      have h := (vacuumEnergyInclusion P).adjoint_inner_right (1 : ℂ) q
      have hinc : vacuumEnergyInclusion P (1 : ℂ) = Interaction.vacuumEnergyLift P := by
        simp [vacuumEnergyInclusion]
      rw [hinc] at h
      simpa using h
    rw [hcoef,hv,hload]
  · intro h
    rw [blockForm_one_row]
    have ho := solveOne_full_equation g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
    change f + ((eps-e-1 : ℝ) : ℂ) • massOperator P f +
      (sourceLinear g P).adjoint c + (coupling g P).adjoint z =
        (energyLift P).adjoint q at ho
    have hs : -((e+1-eps : ℝ) : ℂ) = ((eps-e-1 : ℝ) : ℂ) := by
      push_cast
      ring
    have hv : (sourceLinear g P).adjoint c +
        (1-((e+1-eps : ℝ) : ℂ) • massOperator P) f +
          (coupling g P).adjoint z = (energyLift P).adjoint q := by
      have hn : -(((e+1-eps : ℝ) : ℂ) • massOperator P f) =
          ((eps-e-1 : ℝ) : ℂ) • massOperator P f :=
        (neg_smul ((e+1-eps : ℝ) : ℂ) (massOperator P f)).symm.trans
          (congrArg (fun r : ℂ => r • massOperator P f) hs)
      have hdiag : (1-((e+1-eps : ℝ) : ℂ) • massOperator P) f =
          f + ((eps-e-1 : ℝ) : ℂ) • massOperator P f := by
        calc
          _ = f - ((e+1-eps : ℝ) : ℂ) • massOperator P f := rfl
          _ = f + -(((e+1-eps : ℝ) : ℂ) • massOperator P f) := sub_eq_add_neg _ _
          _ = _ := congrArg (fun y : Energy.OneParticleSpace P => f+y) hn
      have heq := congrArg (fun y : Energy.OneParticleSpace P =>
        (sourceLinear g P).adjoint c + y + (coupling g P).adjoint z) hdiag
      exact heq.trans (by
        calc
          _ = f + ((eps-e-1 : ℝ) : ℂ) • massOperator P f +
              (sourceLinear g P).adjoint c + (coupling g P).adjoint z := by abel
          _ = _ := ho)
    rw [hv,(energyLift P).adjoint_inner_right]
  · intro w
    rw [blockForm_high_row]
    have hh := solveHigh_equation g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
    change highOperator g P (e+1-eps) z + coupling g P f =
      (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint q at hh
    have hh' : coupling g P f + highOperator g P (e+1-eps) z =
        (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint q := by simpa only [add_comm] using hh
    rw [hh',(Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint_inner_right]
    rfl

end WeakCoupling.Feshbach
