module

public import WeakCoupling.PullThrough.Operator.CoreWeakInverse
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Inverting the residual almost everywhere

The energy-valued cutoff residual is inverted pointwise using the physical cutoff
resolvent. A common almost-everywhere set gives a vector identity compatible with every
energy-space test.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

theorem cutoff_fixedWeakField_physical_ae (m : ℕ) (e : ℝ) (p0 : Fock.Momentum)
    (hm : m ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Lambda : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (q : Fock.Momentum → Fock.Momentum)
    (U : Lp (Hamiltonian.HighEnergySpace (-p0) m) 2 ((volume : Measure Fock.Momentum).restrict K))
    (F : Lp (Hamiltonian.HighSectorSpace m) 2 ((volume : Measure Fock.Momentum).restrict K))
    (hEq : ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      Cutoff.Convergence.formOperator m e p0 (q k) hm he g Lambda (U k)=(Hamiltonian.highEnergyEmbedding (-p0) m).adjoint (F k)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      Hamiltonian.highEnergyEmbedding (-p0) m (U k)=Cutoff.Inverse.resolvent m e (q k) he Lambda g hg hs (F k) := by
  filter_upwards [hEq] with k hk
  exact cutoff_fixedWeakSolution_physical m e p0 (q k) hm he g hg hs Lambda (U k) (F k) hk

theorem cutoff_fixedWeakField_Lp (m : ℕ) (e : ℝ) (p0 : Fock.Momentum)
    (hm : m ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Lambda : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (q : Fock.Momentum → Fock.Momentum)
    (U : Lp (Hamiltonian.HighEnergySpace (-p0) m) 2 ((volume : Measure Fock.Momentum).restrict K))
    (F G : Lp (Hamiltonian.HighSectorSpace m) 2 ((volume : Measure Fock.Momentum).restrict K))
    (hEq : ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      Cutoff.Convergence.formOperator m e p0 (q k) hm he g Lambda (U k)=(Hamiltonian.highEnergyEmbedding (-p0) m).adjoint (F k))
    (hG : G =ᵐ[(volume : Measure Fock.Momentum).restrict K]
      (fun k => Cutoff.Inverse.resolvent m e (q k) he Lambda g hg hs (F k))) :
    (Hamiltonian.highEnergyEmbedding (-p0) m).compLp U=G := by
  apply Lp.ext
  filter_upwards [(Hamiltonian.highEnergyEmbedding (-p0) m).coeFn_compLp U,
    cutoff_fixedWeakField_physical_ae m e p0 hm he g hg hs Lambda K q U F hEq,hG] with k hj hu hgk
  rw [hj,hu,hgk]

end WeakCoupling.PullThrough.Operator
