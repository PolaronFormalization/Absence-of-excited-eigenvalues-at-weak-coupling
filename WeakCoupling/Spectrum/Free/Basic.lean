module

public import WeakCoupling.Spectrum.Free.Inverse
public import WeakCoupling.Spectrum.Free.Vacuum

/-!
# Spectrum — Free — Basic

The free fiber spectrum below energy one and its vacuum eigenvector.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
namespace WeakCoupling.Spectrum.Free

theorem freeCoupling_resolvent (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1)
    (hv : lam ≠ ‖P‖^2) : lam ∈ LinearPMap.realResolventSet (hamiltonian 0 P) := by
  rw [Hamiltonian.zero_coupling]
  exact ⟨freeReciprocalAction P lam hl, freeReciprocalAction_isResolvent P lam hl hv⟩

theorem freeCoupling_groundEnergy (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    LinearPMap.groundEnergy (hamiltonian 0 P) = ‖P‖^2 := by
  have hlt : ‖P‖^2 < 1 := by nlinarith [norm_nonneg P]
  apply LinearPMap.groundEnergy_eq_of_bottom (fiberHamiltonian_zero_vacuum P).mem_realSpectrum
  intro lam hlam
  exact freeCoupling_resolvent P lam (hlam.trans hlt) (ne_of_lt hlam)

theorem freeCoupling_spectrum (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    LinearPMap.realSpectrum (hamiltonian 0 P) ∩ Set.Iio 1 = {‖P‖^2} := by
  ext lam
  constructor
  · rintro ⟨hs,hl⟩
    change lam = ‖P‖^2
    by_contra hne
    exact hs (freeCoupling_resolvent P lam hl hne)
  · intro h
    have he : lam = ‖P‖^2 := h
    subst lam
    exact ⟨(fiberHamiltonian_zero_vacuum P).mem_realSpectrum,by
      change ‖P‖^2 < 1
      nlinarith [norm_nonneg P]⟩

theorem freeCoupling (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    LinearPMap.groundEnergy (hamiltonian 0 P) = ‖P‖^2 ∧
    LinearPMap.groundEnergy (hamiltonian 0 0) = 0 ∧
    LinearPMap.realSpectrum (hamiltonian 0 P) ∩ Set.Iio 1 = {‖P‖^2} := by
  refine ⟨freeCoupling_groundEnergy P hP,?_,freeCoupling_spectrum P hP⟩
  simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using
    freeCoupling_groundEnergy (0 : Fock.Momentum) (by norm_num)

/-- At zero coupling, the vacuum is the only spectral value below the threshold. -/
theorem absence (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    (LinearPMap.realSpectrum (hamiltonian 0 P) ∩
      Set.Iio (LinearPMap.groundEnergy (hamiltonian 0 0)+1) =
      {LinearPMap.groundEnergy (hamiltonian 0 P)}) ∧
    LinearPMap.HasEigenvalue (hamiltonian 0 P) (LinearPMap.groundEnergy (hamiltonian 0 P)) := by
  have hz := (freeCoupling P hP).2.1
  rw [hz,zero_add,freeCoupling_groundEnergy P hP]
  exact ⟨freeCoupling_spectrum P hP,fiberHamiltonian_zero_vacuum P⟩

end WeakCoupling.Spectrum.Free
