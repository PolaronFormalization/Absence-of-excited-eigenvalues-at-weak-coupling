module

public import WeakCoupling.Symmetry.ShiftedForms

/-!
# Indexed Forms

The same form symmetries at every finite cutoff and at the singular index, with
arbitrary real spectral shift.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem indexedFiberForm_conjugation (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (w u : EnergySpace P) :
    (Hamiltonian.form g P i).form (energyConjugation P w) (energyConjugation P u) =
      (starRingEnd ℂ) ((Hamiltonian.form g P i).form w u) := by
  cases i with
  | none => exact fiberTotalForm_conjugation g P w u
  | some Λ =>
    rw [Hamiltonian.form_cutoff_apply,Hamiltonian.form_cutoff_apply,freeFiberForm_conjugation,
      cutoffInteraction_conjugation,map_add]

theorem indexedFiberForm_reflection (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (w u : EnergySpace P) :
    (Hamiltonian.form g (-P) i).form (energyReflection P w) (energyReflection P u) =
      (Hamiltonian.form g P i).form w u := by
  cases i with
  | none => exact fiberTotalForm_reflection g P w u
  | some Λ =>
    rw [Hamiltonian.form_cutoff_apply,Hamiltonian.form_cutoff_apply,freeFiberForm_reflection,
      cutoffInteraction_reflection]

theorem indexedShiftedFiberForm_conjugation (g lam : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (w u : EnergySpace P) :
    (Hamiltonian.form g P i).form (energyConjugation P w) (energyConjugation P u) -
        (lam : ℂ)*⟪Energy.embedding P (energyConjugation P w),Energy.embedding P (energyConjugation P u)⟫_ℂ =
      (starRingEnd ℂ) ((Hamiltonian.form g P i).form w u -
        (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ) := by
  rw [indexedFiberForm_conjugation,energyConjugation_intertwines,energyConjugation_intertwines,
    fockConjugation_inner,map_sub,map_mul,Complex.conj_ofReal]

theorem indexedShiftedFiberForm_reflection (g lam : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (w u : EnergySpace P) :
    (Hamiltonian.form g (-P) i).form (energyReflection P w) (energyReflection P u) -
        (lam : ℂ)*⟪Energy.embedding (-P) (energyReflection P w),Energy.embedding (-P) (energyReflection P u)⟫_ℂ =
      (Hamiltonian.form g P i).form w u - (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ := by
  rw [indexedFiberForm_reflection,energyReflection_intertwines,energyReflection_intertwines]
  exact congrArg (fun z : ℂ => (Hamiltonian.form g P i).form w u - (lam : ℂ)*z)
    (Energy.Domains.reflectionEquiv.inner_map_map _ _)

end WeakCoupling.Symmetry
