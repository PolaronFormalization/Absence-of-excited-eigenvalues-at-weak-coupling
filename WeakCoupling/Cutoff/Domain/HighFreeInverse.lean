module

public import WeakCoupling.Cutoff.Domain.NumberInverse
public import WeakCoupling.Hamiltonian.Compression

/-!
# The shifted free inverse on high sectors

The shifted free inverse preserves every high-sector subspace. Restricting it gives
bounded physical and energy-space inverses with the same norm estimates.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Cutoff.Domain

variable (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) (n : ℕ)

theorem freeShiftInverse_preserves_high (f : Hamiltonian.HighSectorSpace n) :
    freeShiftInverse P c hc (f : Fock.Space) ∈ Hamiltonian.HighSectorSpace n := by
  apply (Hamiltonian.highSector_mem_iff n _).mpr
  apply lp.ext
  funext m
  rw [Fock.highSectorProjection_apply]
  split_ifs with hnm
  · rfl
  · have hf : (f : Fock.Space) m=0 := by
      have h := congrArg (fun v : Fock.Space => v m) ((Hamiltonian.highSector_mem_iff n f).mp f.property)
      rw [Fock.highSectorProjection_apply,ite_eq_right hnm] at h
      exact h.symm
    apply Eq.symm
    apply (Energy.physicalSector m).injective
    apply Lp.ext
    rw [map_zero]
    have hw := freeShiftInverse_weighted_ae P c hc (f : Fock.Space) m
    rw [hf,map_zero] at hw
    filter_upwards [hw,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure m)] with K hw hz
    have hW : (freeShiftWeight P c m K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ne_of_gt (zero_lt_one.trans_le (freeShiftWeight_lower P c hc m K)))
    have hm : Energy.physicalSector m (freeShiftInverse P c hc (f : Fock.Space) m) K=0 :=
      (mul_eq_zero.mp (hw.trans hz)).resolve_left hW
    exact hm.trans hz.symm

def freeShiftHighInverse : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  ((freeShiftInverse P c hc).comp (Hamiltonian.HighSectorSpace n).subtypeL).codRestrict _
    (freeShiftInverse_preserves_high P c hc n)

@[simp] theorem freeShiftHighInverse_val (f : Hamiltonian.HighSectorSpace n) :
    (freeShiftHighInverse P c hc n f : Fock.Space)=freeShiftInverse P c hc (f : Fock.Space) := rfl

def freeShiftHighEnergyInverse : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighEnergySpace P n :=
  ((freeShiftEnergyInverse P c hc).comp (Hamiltonian.HighSectorSpace n).subtypeL).codRestrict _ (by
    intro f
    apply (Hamiltonian.highEnergy_mem_iff P n _).mpr
    apply Energy.embedding_injective P
    rw [Energy.highProjection_intertwines]
    change Fock.highSectorProjection n (Energy.embedding P (freeShiftEnergyInverse P c hc (f : Fock.Space)))=
      Energy.embedding P (freeShiftEnergyInverse P c hc (f : Fock.Space))
    rw [freeShiftEnergyInverse_physical]
    exact (Hamiltonian.highSector_mem_iff n _).mp (freeShiftInverse_preserves_high P c hc n f))

theorem freeShiftHighEnergyInverse_physical (f : Hamiltonian.HighSectorSpace n) :
    Hamiltonian.highEnergyEmbedding P n (freeShiftHighEnergyInverse P c hc n f)=freeShiftHighInverse P c hc n f := by
  apply Subtype.ext
  exact freeShiftEnergyInverse_physical P c hc f

theorem freeShiftHighEnergyInverse_norm_le (f : Hamiltonian.HighSectorSpace n) :
    ‖freeShiftHighEnergyInverse P c hc n f‖ ≤ (Real.sqrt c)⁻¹*‖f‖ :=
  freeShiftEnergyInverse_norm_le P c hc f

end WeakCoupling.Cutoff.Domain
