module

public import WeakCoupling.Cutoff.Domain.HighNeumannSolver
public import WeakCoupling.Analysis.Forms.Shift
public import WeakCoupling.Cutoff.Domain.HighFreeDomain

/-!
# Equality of compressed cutoff and free domains

The compressed shifted solution gives the reverse inclusion between the cutoff and free
high-sector domains. The two domains are equal for every finite ultraviolet cutoff.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Domain

theorem highDomain_subset_freeDomain (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) :
    (Hamiltonian.compressed g P n (some Λ)).domain ≤ HighFreePhysicalDomain P n := by
  obtain ⟨c,hc,hshift,hsmall⟩ := high_neumann_shift_exists g P n Λ
    (Hamiltonian.compressedForm g P n (some Λ)).shift
  intro u hu
  let U : (Hamiltonian.compressed g P n (some Λ)).domain := ⟨u,hu⟩
  let z := Hamiltonian.compressed g P n (some Λ) U+(c : ℂ) • u
  let v := highShiftSolution g P n Λ c hc z
  have hvH := highShiftSolution_mem_cutoff g P n Λ c hc hsmall z
  have hvF := highShiftSolution_mem_free g P n Λ c hc z
  let W : (Hamiltonian.compressed g P n (some Λ)).domain := ⟨v,hvH⟩
  have hs := highShiftSolution_equation g P n Λ c hc hsmall z
  have hz : Hamiltonian.compressed g P n (some Λ) (U-W)+(c : ℂ) •
      ((U-W : (Hamiltonian.compressed g P n (some Λ)).domain) : Hamiltonian.HighSectorSpace n)=0 := by
    have hmap := (Hamiltonian.compressed g P n (some Λ)).toFun.map_sub U W
    have hco : ((U-W : (Hamiltonian.compressed g P n (some Λ)).domain) : Hamiltonian.HighSectorSpace n)=u-v := rfl
    change (Hamiltonian.compressed g P n (some Λ)).toFun (U-W)+(c : ℂ) •
      ((U-W : (Hamiltonian.compressed g P n (some Λ)).domain) : Hamiltonian.HighSectorSpace n)=0
    rw [hmap,hco]
    calc
      _ = (Hamiltonian.compressed g P n (some Λ) U+(c : ℂ) • u)-
          (Hamiltonian.compressed g P n (some Λ) W+(c : ℂ) • v) := by
        change (Hamiltonian.compressed g P n (some Λ)).toFun U-(Hamiltonian.compressed g P n (some Λ)).toFun W+
          (c : ℂ) • (u-v)=((Hamiltonian.compressed g P n (some Λ)).toFun U+(c : ℂ) • u)-
            ((Hamiltonian.compressed g P n (some Λ)).toFun W+(c : ℂ) • v)
        rw [smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr hs.symm
  have hzero := Analysis.Forms.shift_kernel (Hamiltonian.compressedForm g P n (some Λ)) c hshift.le (U-W) hz
  have heq : u=v := sub_eq_zero.mp hzero
  change (u : Fock.Space) ∈ (Energy.freeOperator P).domain
  rw [heq]
  exact hvF

theorem highDomain_eq_freeDomain (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) :
    (Hamiltonian.compressed g P n (some Λ)).domain=HighFreePhysicalDomain P n :=
  le_antisymm (highDomain_subset_freeDomain g P n Λ) (highFreeDomain_subset_domain g P n Λ)

end WeakCoupling.Cutoff.Domain
