module

public import WeakCoupling.GroundState.BlockInverse

/-!
# Hilbert Split

The bounded energy decomposition expressed in the Hilbert product, so its adjoints and
form representatives use the graph norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.GroundState

def hilbertSplit (P : Fock.Momentum) :
    EnergySpace P →L[ℂ] WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Hamiltonian.HighEnergySpace P 1)).symm.toContinuousLinearMap.comp
    (energySplit P)

def hilbertJoin (P : Fock.Momentum) :
    WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ] EnergySpace P :=
  (energyJoin P).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Hamiltonian.HighEnergySpace P 1)).toContinuousLinearMap

theorem hilbertJoin_split (P : Fock.Momentum) (u : EnergySpace P) :
    hilbertJoin P (hilbertSplit P u) = u := by
  change energyJoin P
    ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Hamiltonian.HighEnergySpace P 1))
      ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Hamiltonian.HighEnergySpace P 1)).symm (energySplit P u))) = u
  rw [ContinuousLinearEquiv.apply_symm_apply,energyJoin_split]

theorem hilbertSplit_join (P : Fock.Momentum) (u : WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1)) :
    hilbertSplit P (hilbertJoin P u) = u := by
  change (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Hamiltonian.HighEnergySpace P 1)).symm
    (energySplit P (energyJoin P
      ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Hamiltonian.HighEnergySpace P 1)) u))) = u
  rw [energySplit_join,ContinuousLinearEquiv.symm_apply_apply]

theorem hilbertJoin_split_adjoint (P : Fock.Momentum) (u : EnergySpace P) :
    (hilbertSplit P).adjoint ((hilbertJoin P).adjoint u) = u := by
  have h : (hilbertJoin P).comp (hilbertSplit P) = ContinuousLinearMap.id ℂ (EnergySpace P) :=
    ContinuousLinearMap.ext (hilbertJoin_split P)
  have ha := congrArg ContinuousLinearMap.adjoint h
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at ha
  exact congrArg (fun T : EnergySpace P →L[ℂ] EnergySpace P => T u) ha

theorem hilbertSplit_join_adjoint (P : Fock.Momentum)
    (u : WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1)) :
    (hilbertJoin P).adjoint ((hilbertSplit P).adjoint u) = u := by
  have h : (hilbertSplit P).comp (hilbertJoin P) =
      ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1)) :=
    ContinuousLinearMap.ext (hilbertSplit_join P)
  have ha := congrArg ContinuousLinearMap.adjoint h
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at ha
  exact congrArg (fun T : WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ]
    WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) => T u) ha

theorem hilbertBlockInverse_left (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    (MathPhys.Block.hilbertOperator (blockInverse g P hg lam)).comp
      (MathPhys.Block.hilbertOperator (blockOperator g P lam)) =
      ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1)) := by
  rw [← MathPhys.Block.hilbertOperator_comp,blockInverse_left g P hg lam hF,MathPhys.Block.hilbertOperator_id]

theorem hilbertBlockInverse_right (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    (MathPhys.Block.hilbertOperator (blockOperator g P lam)).comp
      (MathPhys.Block.hilbertOperator (blockInverse g P hg lam)) =
      ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1)) := by
  rw [← MathPhys.Block.hilbertOperator_comp,blockInverse_right g P hg lam hF,MathPhys.Block.hilbertOperator_id]

end WeakCoupling.GroundState
