module

public import WeakCoupling.Cutoff.Convergence.InversePairs
public import WeakCoupling.Cutoff.Convergence.PhysicalResolvent

/-!
# Identifying the weak cutoff inverse

A vector solving the fixed-energy cutoff weak equation is the physical cutoff resolvent
applied to its source. The identification includes the operator-domain membership
required by the equation.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (e : ℝ) (p0 q : Fock.Momentum) (hm : m ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Lambda : Analysis.PositiveCutoff)
include hg hs

theorem cutoffCommonFormOperator_injective :
    Function.Injective (Cutoff.Convergence.formOperator m e p0 q hm he g Lambda) := by
  have hleft : Function.LeftInverse (Cutoff.Inverse.referenceInverse m e p0 q hm he g hg hs Lambda)
      (Cutoff.Convergence.formOperator m e p0 q hm he g Lambda) := by
    intro u
    exact congrArg (fun T : Hamiltonian.HighEnergySpace (-p0) m →L[ℂ] Hamiltonian.HighEnergySpace (-p0) m => T u)
      (Cutoff.Convergence.formOperator_inverse_pair m e p0 q hm he g hg hs Lambda).1
  exact hleft.injective

theorem cutoff_fixedWeakSolution_physical (U : Hamiltonian.HighEnergySpace (-p0) m) (F : Hamiltonian.HighSectorSpace m)
    (hEq : Cutoff.Convergence.formOperator m e p0 q hm he g Lambda U=(Hamiltonian.highEnergyEmbedding (-p0) m).adjoint F) :
    Hamiltonian.highEnergyEmbedding (-p0) m U=Cutoff.Inverse.resolvent m e q he Lambda g hg hs F := by
  have hleft := congrArg (fun T : Hamiltonian.HighEnergySpace (-p0) m →L[ℂ] Hamiltonian.HighEnergySpace (-p0) m => T U)
    (Cutoff.Convergence.formOperator_inverse_pair m e p0 q hm he g hg hs Lambda).1
  change Cutoff.Inverse.referenceInverse m e p0 q hm he g hg hs Lambda
    (Cutoff.Convergence.formOperator m e p0 q hm he g Lambda U)=U at hleft
  rw [hEq] at hleft
  rw [←hleft]
  exact congrArg (fun T : Hamiltonian.HighSectorSpace m →L[ℂ] Hamiltonian.HighSectorSpace m => T F)
    (Cutoff.Convergence.referenceInverse_physical m e p0 q hm he g hg hs Lambda)

end WeakCoupling.PullThrough.Operator
