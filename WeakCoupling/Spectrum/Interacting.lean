module

public import WeakCoupling.SmallCoupling.Selection
public import WeakCoupling.Feshbach.Resolvent

/-!
# Interacting

Exclusion of every non-ground spectral point below the one-phonon threshold at small
nonzero coupling.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Spectrum

/-- The exhaustive low/near-threshold split excludes the full real spectrum,
with the boundary lambda=L assigned to the near-threshold case. -/
theorem absence_of_small_nonzero_coupling (g : ℝ) (P : Fock.Momentum) (_hg0 : g ≠ 0)
    (hP : ‖P‖ ≤ 1/4) (hnum : SmallCoupling.Smallness g)
    (hL : (7/8 : ℝ) ≤ Interaction.Sectors.nonvacuumThreshold g)
    (heLower : -(1/8 : ℝ) ≤ LinearPMap.groundEnergy (hamiltonian g 0))
    (heUpper : LinearPMap.groundEnergy (hamiltonian g 0) ≤ 0)
    (hVac : SmallCoupling.GroundStateBounds g P) (hPos : SmallCoupling.Positivity g) :
    (LinearPMap.realSpectrum (hamiltonian g P) ∩ Set.Iio (LinearPMap.groundEnergy (hamiltonian g 0)+1) =
      {LinearPMap.groundEnergy (hamiltonian g P)}) ∧
    LinearPMap.HasEigenvalue (hamiltonian g P) (LinearPMap.groundEnergy (hamiltonian g P)) := by
  obtain ⟨he,hquarter,hgroundLower,hquadratic,hpositive⟩ := hPos
  refine ⟨?_,hVac.2.2.2⟩
  ext lam
  constructor
  · rintro ⟨hspectrum,hlam⟩
    change lam = LinearPMap.groundEnergy (hamiltonian g P)
    by_contra hne
    by_cases hlow : lam < Interaction.Sectors.nonvacuumThreshold g
    · have hin : lam ∈ LinearPMap.realSpectrum (hamiltonian g P) ∩ Set.Iio (Interaction.Sectors.nonvacuumThreshold g) :=
        ⟨hspectrum,hlow⟩
      rw [hVac.2.2.1] at hin
      exact hne hin
    · have hnear : Interaction.Sectors.nonvacuumThreshold g ≤ lam := le_of_not_gt hlow
      let eps := LinearPMap.groundEnergy (hamiltonian g 0)+1-lam
      have heps : 0 < eps := sub_pos.mpr hlam
      have hepsUpper : eps ≤ 1/8 := by dsimp [eps]; linarith
      have hd : (1/2 : ℝ) ≤ Feshbach.vacuumDenominator (LinearPMap.groundEnergy (hamiltonian g 0)) eps P := by
        have hmargin := SmallCoupling.window_denominator _ ‖P‖ eps heLower (norm_nonneg P) hP hepsUpper
        change (1/2 : ℝ) ≤ 1+LinearPMap.groundEnergy (hamiltonian g 0)-‖P‖^2-eps
        linarith
      have hSP := (Feshbach.resolvent_of_nonnegative g (LinearPMap.groundEnergy (hamiltonian g 0)) eps P hquarter hgroundLower
        heUpper heps.le hquadratic hd hnum.2.2.2.2.2).2.2.2
      have hres : LinearPMap.groundEnergy (hamiltonian g 0)+1-eps ∈ LinearPMap.realResolventSet (hamiltonian g P) :=
        hSP (hpositive P hP) heps
      have heq : LinearPMap.groundEnergy (hamiltonian g 0)+1-eps = lam := by dsimp [eps]; ring
      rw [heq] at hres
      exact hspectrum hres
  · intro h
    have heq : lam = LinearPMap.groundEnergy (hamiltonian g P) := h
    subst lam
    refine ⟨hVac.2.2.2.mem_realSpectrum,?_⟩
    have hu := hVac.1
    change LinearPMap.groundEnergy (hamiltonian g P) < LinearPMap.groundEnergy (hamiltonian g 0)+1
    nlinarith [norm_nonneg P]

/-- A single positive coupling cutoff excludes every excited subthreshold spectral point. -/
theorem absence_nonzero : ∃ s : ℝ, 0 < s ∧ ∀ (g : ℝ) (P : Fock.Momentum),
    g ≠ 0 → |g| < s → ‖P‖ ≤ 1/4 →
    (LinearPMap.realSpectrum (hamiltonian g P) ∩ Set.Iio (LinearPMap.groundEnergy (hamiltonian g 0)+1) =
      {LinearPMap.groundEnergy (hamiltonian g P)}) ∧
    LinearPMap.HasEigenvalue (hamiltonian g P) (LinearPMap.groundEnergy (hamiltonian g P)) := by
  obtain ⟨I,K,Cm,CW,CD,hI,hK,hCm,hCW,hCD,hIntegral,hKernel,hs,hData⟩ := SmallCoupling.exists_coupling_cutoff
  refine ⟨SmallCoupling.couplingCutoff I K Cm,hs,?_⟩
  intro g P hg0 hgs hP
  obtain ⟨hnum,_hAux,hL,heLower,heUpper,hVac,_hWeighted,hPos⟩ := hData g hgs
  exact absence_of_small_nonzero_coupling g P hg0 hP hnum hL heLower heUpper (hVac P hP) (hPos hg0)

end WeakCoupling.Spectrum
