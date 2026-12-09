module

public import WeakCoupling.Resolvent.Auxiliary.AuxiliaryFields
public import WeakCoupling.Feshbach.PhysicalInverse
public import WeakCoupling.GroundState.ScalarIdentities

/-!
# Identifying the auxiliary resolvents

Uniqueness of a two-sided resolvent identifies the auxiliary inverse with the high-sector Feshbach inverse. The source pairing agrees with the vacuum Schur function, so a vacuum root gives the corresponding self-energy identity.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1/4) (hM : resolventConstant * |g| ≤ 1/2)

theorem resolvent_two_eq (P : Fock.Momentum)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    resolvent 2 e (-P) he g (hg.trans (by norm_num)) hM =
      Feshbach.highResolvent g e 0 P hg heLower he.2 (by norm_num) hsmall := by
  have ha := resolvent_isResolvent 2 e (-P) (by norm_num) he g (hg.trans (by norm_num)) hM
  have hscalar : e-1+(2 : ℝ) = e+1 := by ring
  have ha' : LinearPMap.IsResolvent (Hamiltonian.compressed g P 2 none) ((e+1 : ℝ) : ℂ)
      (resolvent 2 e (-P) he g (hg.trans (by norm_num)) hM) := by
    simpa only [neg_neg,Nat.cast_ofNat,hscalar] using ha
  have hleft : Feshbach.highInverse g e 0 P hg heLower he.2 (by norm_num) hsmall *
      Feshbach.highOperator g P (e+1-0) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact Feshbach.highInverse_left_apply g e 0 P hg heLower he.2 (by norm_num) hsmall u
  have hright : Feshbach.highOperator g P (e+1-0) *
      Feshbach.highInverse g e 0 P hg heLower he.2 (by norm_num) hsmall = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact Feshbach.highInverse_right_apply g e 0 P hg heLower he.2 (by norm_num) hsmall u
  have hb := Analysis.Forms.physicalEnergyInverse_isResolvent (Hamiltonian.compressedForm g P 2 none) (e+1-0)
    (Feshbach.highOperator g P (e+1-0)) (Feshbach.highInverse g e 0 P hg heLower he.2 (by norm_num) hsmall)
    (Feshbach.highOperator_spec g P (e+1-0)) hleft hright
  have hb' : LinearPMap.IsResolvent (Hamiltonian.compressed g P 2 none) ((e+1 : ℝ) : ℂ)
      (Feshbach.highResolvent g e 0 P hg heLower he.2 (by norm_num) hsmall) := by
    change LinearPMap.IsResolvent (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.compressedForm g P 2 none))
      ((e+1 : ℝ) : ℂ) (Analysis.Forms.physicalEnergyInverse (Hamiltonian.compressedForm g P 2 none)
        (Feshbach.highInverse g e 0 P hg heLower he.2 (by norm_num) hsmall))
    simpa only [sub_zero] using hb
  exact LinearPMap.IsResolvent.unique ha' hb'

theorem x_eq_twoSector (P : Fock.Momentum)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    x e he g (hg.trans (by norm_num)) hM P =
      (Hamiltonian.HighSectorSpace 2).subtypeL.comp
        ((Feshbach.highResolvent g e 0 P hg heLower he.2 (by norm_num) hsmall).comp (Hamiltonian.highSectorProject 2)) := by
  unfold x extendedResolvent
  rw [resolvent_two_eq e he g hg hM P heLower hsmall]

theorem selfEnergy_at_vacuum_root (hthr : e < Interaction.Sectors.nonvacuumThreshold g)
    (hroot : GroundState.schurFunction g (-p) hg ⟨e,hthr⟩ = 0) :
    selfEnergy e p he g (hg.trans (by norm_num)) hM = e-‖p‖^2 := by
  let hg1 : |g| ≤ 1 := hg.trans (by norm_num)
  let u := groundSourceEnergy e p he g hg1 hM
  have hx : u = GroundState.sourceSolution g (-p) e hg hthr := by
    apply Symmetry.compressedCoerciveSolution_unique (GroundState.nonvacuumCoercivity g (-p) e hg hthr)
      (Symmetry.highFiberSourceLoad g (-p) 1) u
    intro w
    have hi : ⟪Hamiltonian.highEnergyEmbedding (-p) 1 w,Hamiltonian.highEnergyEmbedding (-p) 1 u⟫_ℂ =
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ := by
      change ⟪(Hamiltonian.highEnergyEmbedding (-p) 1 w : Fock.Space),
        (Hamiltonian.highEnergyEmbedding (-p) 1 u : Fock.Space)⟫_ℂ = _
      rw [Hamiltonian.highEnergyEmbedding_apply,Hamiltonian.highEnergyEmbedding_apply]
    rw [hi]
    exact groundSourceEnergy_weak e p he g hg1 hM w
  have hv := GroundState.sourceSolution_sourceValue g (-p) hg (⟨e,hthr⟩ : Set.Iio (Interaction.Sectors.nonvacuumThreshold g))
  change -(Symmetry.highFiberSourceLoad g (-p) 1 u).re = e-‖p‖^2
  rw [hx,hv,Complex.ofReal_re]
  change ‖-p‖^2-e-GroundState.vacuumSelfEnergy g (-p) hg ⟨e,hthr⟩ = 0 at hroot
  rw [norm_neg] at hroot
  linarith

theorem selfEnergy_zero_of_vacuum_root (hthr : e < Interaction.Sectors.nonvacuumThreshold g)
    (hroot : GroundState.schurFunction g 0 hg ⟨e,hthr⟩ = 0) :
    selfEnergy e 0 he g (hg.trans (by norm_num)) hM = e := by
  have h := selfEnergy_at_vacuum_root e 0 he g hg hM hthr (by simpa only [neg_zero] using hroot)
  simpa only [norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero] using h

end WeakCoupling.Resolvent.Auxiliary
