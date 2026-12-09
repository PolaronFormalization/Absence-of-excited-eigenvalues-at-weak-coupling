module

public import WeakCoupling.Cutoff.Domain.NeumannSolver
public import WeakCoupling.Analysis.Forms.Shift

/-!
# Equality of cutoff and free operator domains

The shifted Neumann solution and self-adjoint uniqueness give the reverse domain
inclusion. Together with the free-to-cutoff inclusion, this proves equality of the
cutoff fiber operator domain and the free domain.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Domain

theorem domain_subset_freeDomain (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    (Hamiltonian.cutoff g P Λ).domain ≤ (Energy.freeOperator P).domain := by
  obtain ⟨c,hc,hshift,hsmall⟩ := neumann_shift_exists g P Λ
    (Hamiltonian.form g P (some Λ)).shift
  intro u hu
  let U : (Hamiltonian.cutoff g P Λ).domain := ⟨u,hu⟩
  let z := Hamiltonian.cutoff g P Λ U+(c : ℂ) • u
  let v := shiftSolution g P Λ c hc z
  have hvH := shiftSolution_mem_cutoff g P Λ c hc hsmall z
  have hvF := shiftSolution_mem_free g P Λ c hc z
  let W : (Hamiltonian.cutoff g P Λ).domain := ⟨v,hvH⟩
  have hs := shiftSolution_equation g P Λ c hc hsmall z
  have hz : Hamiltonian.cutoff g P Λ (U-W)+(c : ℂ) • ((U-W : (Hamiltonian.cutoff g P Λ).domain) : Fock.Space)=0 := by
    have hmap := (Hamiltonian.cutoff g P Λ).toFun.map_sub U W
    have hco : ((U-W : (Hamiltonian.cutoff g P Λ).domain) : Fock.Space)=u-v := rfl
    change (Hamiltonian.cutoff g P Λ).toFun (U-W)+(c : ℂ) •
      ((U-W : (Hamiltonian.cutoff g P Λ).domain) : Fock.Space)=0
    rw [hmap,hco]
    calc
      _ = (Hamiltonian.cutoff g P Λ U+(c : ℂ) • u)-
          (Hamiltonian.cutoff g P Λ W+(c : ℂ) • v) := by
        change (Hamiltonian.cutoff g P Λ).toFun U-(Hamiltonian.cutoff g P Λ).toFun W+
          (c : ℂ) • (u-v)=((Hamiltonian.cutoff g P Λ).toFun U+(c : ℂ) • u)-
            ((Hamiltonian.cutoff g P Λ).toFun W+(c : ℂ) • v)
        rw [smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr hs.symm
  have hzero := Analysis.Forms.shift_kernel (Hamiltonian.form g P (some Λ)) c hshift.le (U-W) hz
  have heq : u=v := sub_eq_zero.mp hzero
  rw [heq]
  exact hvF

theorem domain_eq_freeDomain (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    (Hamiltonian.cutoff g P Λ).domain=(Energy.freeOperator P).domain :=
  le_antisymm (domain_subset_freeDomain g P Λ) (freeDomain_subset_domain g P Λ)

end WeakCoupling.Cutoff.Domain
