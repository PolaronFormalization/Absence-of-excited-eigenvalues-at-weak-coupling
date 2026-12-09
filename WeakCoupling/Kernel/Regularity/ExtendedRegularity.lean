module

public import WeakCoupling.Resolvent.Regularity.InverseSmooth
public import WeakCoupling.Kernel.Construction.KernelDefinitions

/-!
# Regularity of extended resolvents

Extending a compressed bounded operator by zero is a bounded real-linear operation. It therefore preserves the parameter regularity of the auxiliary resolvent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal

local instance extendHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance extendEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance extendEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance extendFockEndGroup : NormedAddCommGroup (Fock.Space →L[ℂ] Fock.Space) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance extendFockEndReal : NormedSpace ℝ (Fock.Space →L[ℂ] Fock.Space) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Fock.Space)).toNormedSpace

/-- Zero extension is a bounded real-linear map of operator carriers. -/
def extendEnd (n : ℕ) :
    (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) →L[ℝ]
      (Fock.Space →L[ℂ] Fock.Space) where
  toFun T := (Hamiltonian.HighSectorSpace n).subtypeL.comp (T.comp (Hamiltonian.highSectorProject n))
  map_add' T S := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  cont := (continuous_id.clm_comp_const (Hamiltonian.highSectorProject n)).const_clm_comp
    (Hamiltonian.HighSectorSpace n).subtypeL

theorem auxiliaryExtendedResolvent_contDiff (n : ℕ) (e : ℝ) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.extendedResolvent n e p he g hg hs) := by
  have hR : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.resolvent n e p he g hg hs) := by
    simpa only [] using! Resolvent.Regularity.resolvent_contDiff g n e hn he hg hs
  simpa only [Function.comp_def,extendEnd,Resolvent.Auxiliary.extendedResolvent] using!
    (extendEnd n).contDiff.comp hR

end WeakCoupling.Kernel.Regularity
