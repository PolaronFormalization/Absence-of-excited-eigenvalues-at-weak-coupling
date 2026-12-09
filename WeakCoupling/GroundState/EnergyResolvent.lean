module

public import WeakCoupling.GroundState.BlockForm
public import WeakCoupling.GroundState.HilbertSplit
public import WeakCoupling.Analysis.Forms.Resolvent

/-!
# Energy Resolvent

Full-domain physical resolvent from the vacuum Schur block inverse, transported through
the complete energy decomposition.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

def vacuumEnergyOperator (g : ℝ) (P : Fock.Momentum) (lam : ℝ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (hilbertSplit P).adjoint.comp
    ((MathPhys.Block.hilbertOperator (blockOperator g P lam)).comp (hilbertSplit P))

def vacuumEnergyInverse (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : EnergySpace P →L[ℂ] EnergySpace P :=
  (hilbertJoin P).comp ((MathPhys.Block.hilbertOperator (blockInverse g P hg lam)).comp
    (hilbertJoin P).adjoint)

theorem vacuumEnergyOperator_spec (g : ℝ) (P : Fock.Momentum) (lam : ℝ) (w u : EnergySpace P) :
    ⟪w,vacuumEnergyOperator g P lam u⟫_ℂ = (Hamiltonian.form g P none).form w u -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ := by
  have hf := blockForm_identity g P lam (energySplit P w) (energySplit P u)
  rw [energyJoin_split,energyJoin_split] at hf
  rw [vacuumEnergyOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (hilbertSplit P).adjoint_inner_right,WithLp.prod_inner_apply]
  change ⟪(energySplit P w).1,(blockOperator g P lam (energySplit P u)).1⟫_ℂ +
    ⟪(energySplit P w).2,(blockOperator g P lam (energySplit P u)).2⟫_ℂ = _
  exact hf.symm

theorem vacuumEnergyInverse_left (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    vacuumEnergyInverse g P hg lam * vacuumEnergyOperator g P lam = 1 := by
  ext u
  change hilbertJoin P (MathPhys.Block.hilbertOperator (blockInverse g P hg lam)
    ((hilbertJoin P).adjoint ((hilbertSplit P).adjoint
      (MathPhys.Block.hilbertOperator (blockOperator g P lam) (hilbertSplit P u))))) = u
  rw [hilbertSplit_join_adjoint]
  have hi := congrArg (fun T : WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ]
      WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) => T (hilbertSplit P u))
    (hilbertBlockInverse_left g P hg lam hF)
  change MathPhys.Block.hilbertOperator (blockInverse g P hg lam)
    (MathPhys.Block.hilbertOperator (blockOperator g P lam) (hilbertSplit P u)) =
      hilbertSplit P u at hi
  rw [hi,hilbertJoin_split]

theorem vacuumEnergyInverse_right (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    vacuumEnergyOperator g P lam * vacuumEnergyInverse g P hg lam = 1 := by
  ext u
  change (hilbertSplit P).adjoint (MathPhys.Block.hilbertOperator (blockOperator g P lam)
    (hilbertSplit P (hilbertJoin P
      (MathPhys.Block.hilbertOperator (blockInverse g P hg lam) ((hilbertJoin P).adjoint u))))) = u
  rw [hilbertSplit_join]
  have hi := congrArg (fun T : WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ]
      WithLp 2 (ℂ × Hamiltonian.HighEnergySpace P 1) => T ((hilbertJoin P).adjoint u))
    (hilbertBlockInverse_right g P hg lam hF)
  change MathPhys.Block.hilbertOperator (blockOperator g P lam)
    (MathPhys.Block.hilbertOperator (blockInverse g P hg lam) ((hilbertJoin P).adjoint u)) =
      (hilbertJoin P).adjoint u at hi
  rw [hi,hilbertJoin_split_adjoint]

theorem schurFunction_ne_zero_mem_resolvent (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    (lam : ℝ) ∈ LinearPMap.realResolventSet (hamiltonian g P) := by
  refine ⟨Analysis.Forms.physicalEnergyInverse (Hamiltonian.form g P none) (vacuumEnergyInverse g P hg lam),?_⟩
  simpa only [Hamiltonian.form_associatedOperator] using
    Analysis.Forms.physicalEnergyInverse_isResolvent (Hamiltonian.form g P none) lam
    (vacuumEnergyOperator g P lam) (vacuumEnergyInverse g P hg lam)
    (vacuumEnergyOperator_spec g P lam) (vacuumEnergyInverse_left g P hg lam hF)
    (vacuumEnergyInverse_right g P hg lam hF)

end WeakCoupling.GroundState
