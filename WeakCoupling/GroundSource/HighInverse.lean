module

public import WeakCoupling.GroundSource.SectorEquations
public import WeakCoupling.Kernel.Construction.FormCorrectionSingular

/-!
# Applying the high-sector form inverse

The high-sector source equation is solved using its form inverse. The coupling enters
through the energy-dual load, and the resulting response is an energy-space vector.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.GroundSource

private theorem referenceInverse_physical (e : ℝ) (P : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) :
    (Hamiltonian.highEnergyEmbedding P 2).comp
      ((Cutoff.Inverse.singularTwoSectorInverse e P he g hg hs).comp (Hamiltonian.highEnergyEmbedding P 2).adjoint) =
      Resolvent.Auxiliary.resolvent 2 e (-P) he g hg hs := by
  have h := Resolvent.Auxiliary.compressedEnergyInverse_physical 2 e (-P) (by norm_num) he g hg hs
  change (Hamiltonian.highEnergyEmbedding (-(-P)) 2).comp
    ((Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hs).comp
      (Hamiltonian.highEnergyEmbedding (-(-P)) 2).adjoint) = Resolvent.Auxiliary.resolvent 2 e (-P) he g hg hs at h
  rw [neg_neg] at h
  simpa only [Cutoff.Inverse.singularTwoSectorInverse] using h

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def responseEnergy : Hamiltonian.HighEnergySpace 0 2 :=
  Cutoff.Inverse.singularTwoSectorInverse e 0 he g hg hs
    (Feshbach.coupling g 0 (oneEnergy e he g hg hs))

variable (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
  (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8)

include hquarter heLower hquadratic in
theorem high_inverse_energy :
    Cutoff.Inverse.singularTwoSectorInverse e 0 he g hg hs
      ((Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs))) =
      -(highEnergy e he g hg hs) - responseEnergy e he g hg hs := by
  have hleft : Cutoff.Inverse.singularTwoSectorInverse e 0 he g hg hs
      (Feshbach.highOperator g 0 (e+1) (highEnergy e he g hg hs)) = highEnergy e he g hg hs := by
    rw [Kernel.Construction.singularTwoSectorReferenceInverse_eq_threshold e 0 he g hg hs hquarter heLower hquadratic]
    simpa only [sub_zero] using Feshbach.highInverse_left_apply g e 0 0 hquarter heLower he.2
      (by norm_num) hquadratic (highEnergy e he g hg hs)
  have h := congrArg (Cutoff.Inverse.singularTwoSectorInverse e 0 he g hg hs)
    (high_shifted_equation e he g hg hs)
  rw [map_add,map_neg,hleft] at h
  apply eq_sub_iff_add_eq.mpr
  apply eq_neg_iff_add_eq_zero.mpr
  exact ((add_comm _ _).trans (add_assoc _ _ _).symm).trans (eq_neg_iff_add_eq_zero.mp h)

include hquarter heLower hquadratic in
theorem high_inverse_physical :
    Resolvent.Auxiliary.x e he g hg hs 0 (Energy.embedding 0 (highEnergy e he g hg hs : EnergySpace 0)) =
      -(Energy.embedding 0 (highEnergy e he g hg hs : EnergySpace 0)) -
        Energy.embedding 0 (responseEnergy e he g hg hs : EnergySpace 0) := by
  have h := congrArg (Hamiltonian.highEnergyEmbedding 0 2)
    (high_inverse_energy e he g hg hs hquarter heLower hquadratic)
  rw [map_sub,map_neg] at h
  have hp := congrArg (fun R : Hamiltonian.HighSectorSpace 2 →L[ℂ] Hamiltonian.HighSectorSpace 2 =>
    R (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs)))
    (referenceInverse_physical e 0 he g hg hs)
  change Hamiltonian.highEnergyEmbedding 0 2 (Cutoff.Inverse.singularTwoSectorInverse e 0 he g hg hs
    ((Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs)))) =
      Resolvent.Auxiliary.resolvent 2 e (-(0 : Fock.Momentum)) he g hg hs
        (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs)) at hp
  rw [hp] at h
  have hv := congrArg (fun u : Hamiltonian.HighSectorSpace 2 => (u : Fock.Space)) h
  exact (Resolvent.Auxiliary.extendedResolvent_on_high 2 e (-(0 : Fock.Momentum)) he g hg hs
    (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs))).trans hv

end WeakCoupling.GroundSource
