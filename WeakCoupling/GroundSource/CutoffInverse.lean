module

public import WeakCoupling.GroundSource.CutoffSectorEquations
public import WeakCoupling.Kernel.Construction.FormCorrectionPhysical

/-!
# The cutoff high-sector source equation

The cutoff high-sector weak inverse is applied at the fixed reference energy. The
equation retains the physical mass term from the energy embedding and the coupling as an
energy-dual load.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

/-- The cutoff energy operator on sectors with at least two phonons. -/
def cutoffHighOperator (e : ℝ) (P : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (Λ : Analysis.PositiveCutoff) :
    Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 := by
  simpa only [neg_neg] using! Cutoff.Inverse.compressedEnergyOperator 2 e (-P) (by norm_num) he Λ g

private theorem cutoffHighOperator_spec (e : ℝ) (P : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (w u : Hamiltonian.HighEnergySpace P 2) :
    ⟪w,cutoffHighOperator e P he g Λ u⟫_ℂ =
      (Hamiltonian.form g P (some Λ)).form (w : EnergySpace P) (u : EnergySpace P) -
      ((e+1 : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding P 2 w,Hamiltonian.highEnergyEmbedding P 2 u⟫_ℂ := by
  have hspec := Cutoff.Inverse.compressedEnergyOperator_spec 2 e (-P) (by norm_num) he Λ g
  change ∀ w u : Hamiltonian.HighEnergySpace (-(-P)) 2,
    ⟪w,Cutoff.Inverse.compressedEnergyOperator 2 e (-P) (by norm_num) he Λ g u⟫_ℂ =
    (Hamiltonian.form g (-(-P)) (some Λ)).form (w : EnergySpace (-(-P))) (u : EnergySpace (-(-P))) -
    ((e-1+(2 : ℝ) : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-(-P)) 2 w,Hamiltonian.highEnergyEmbedding (-(-P)) 2 u⟫_ℂ at hspec
  rw [neg_neg] at hspec
  have h := hspec w u
  rw [show e-1+(2 : ℝ)=e+1 by ring] at h
  simpa only [cutoffHighOperator] using h

private theorem cutoffHighInverse_left (e : ℝ) (P : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) (Λ : Analysis.PositiveCutoff)
    (u : Hamiltonian.HighEnergySpace P 2) :
    Cutoff.Inverse.twoSectorInverse e P he g hg hs Λ (cutoffHighOperator e P he g Λ u) = u := by
  have hleft := Cutoff.Inverse.compressedEnergyInverse_left 2 e (-P) (by norm_num) he Λ g hg hs
  have hpoint : ∀ v : Hamiltonian.HighEnergySpace (-(-P)) 2,
      Cutoff.Inverse.energyInverse 2 e (-P) (by norm_num) he g hg hs Λ
        (Cutoff.Inverse.compressedEnergyOperator 2 e (-P) (by norm_num) he Λ g v) = v := by
    intro v
    have h := congrArg (fun A : Hamiltonian.HighEnergySpace (-(-P)) 2 →L[ℂ] Hamiltonian.HighEnergySpace (-(-P)) 2 => A v) hleft
    exact (mul_apply_eq_comp
      (Cutoff.Inverse.energyInverse 2 e (-P) (by norm_num) he g hg hs Λ)
      (Cutoff.Inverse.compressedEnergyOperator 2 e (-P) (by norm_num) he Λ g) v).symm.trans
      (h.trans (one_apply_eq_self
        (F := Hamiltonian.HighEnergySpace (-(-P)) 2 →L[ℂ] Hamiltonian.HighEnergySpace (-(-P)) 2) v))
  rw [neg_neg] at hpoint
  have h := hpoint u
  simpa only [Cutoff.Inverse.twoSectorInverse,cutoffHighOperator] using h

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def cutoffResponseEnergy (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighEnergySpace 0 2 :=
  Cutoff.Inverse.twoSectorInverse e 0 he g hg hs Λ
    (Cutoff.Inverse.coupling g 0 Λ (cutoffOneEnergy e he g hg hs Λ))

theorem cutoff_high_shifted_equation (Λ : Analysis.PositiveCutoff) :
    cutoffHighOperator e 0 he g Λ (cutoffHighEnergy e he g hg hs Λ) +
      (Hamiltonian.highEnergyEmbedding 0 2).adjoint
        (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ)) =
      -(Cutoff.Inverse.coupling g 0 Λ (cutoffOneEnergy e he g hg hs Λ)) := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_add_right,inner_neg_right,cutoffHighOperator_spec,
    (Hamiltonian.highEnergyEmbedding 0 2).adjoint_inner_right]
  have h := cutoff_high_equation_test e he g hg hs Λ w
  change (Hamiltonian.form g 0 (some Λ)).form (w : EnergySpace 0)
      (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) -
    (e : ℂ)*⟪Hamiltonian.highEnergyEmbedding 0 2 w,
      Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ)⟫_ℂ = _ at h
  push_cast
  linear_combination h

theorem cutoff_high_inverse_energy (Λ : Analysis.PositiveCutoff) :
    Cutoff.Inverse.twoSectorInverse e 0 he g hg hs Λ
      ((Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ))) =
      -(cutoffHighEnergy e he g hg hs Λ) - cutoffResponseEnergy e he g hg hs Λ := by
  have h := congrArg (Cutoff.Inverse.twoSectorInverse e 0 he g hg hs Λ)
    (cutoff_high_shifted_equation e he g hg hs Λ)
  rw [map_add,map_neg,cutoffHighInverse_left] at h
  apply eq_sub_iff_add_eq.mpr
  apply eq_neg_iff_add_eq_zero.mpr
  exact ((add_comm _ _).trans (add_assoc _ _ _).symm).trans (eq_neg_iff_add_eq_zero.mp h)

theorem cutoff_high_inverse_physical (Λ : Analysis.PositiveCutoff) :
    Cutoff.Inverse.x e he Λ g hg hs 0
      (Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)) =
      -(Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)) -
        Energy.embedding 0 (cutoffResponseEnergy e he g hg hs Λ : EnergySpace 0) := by
  have h := congrArg (Hamiltonian.highEnergyEmbedding 0 2) (cutoff_high_inverse_energy e he g hg hs Λ)
  rw [map_sub,map_neg] at h
  have hp := congrArg (fun R : Hamiltonian.HighSectorSpace 2 →L[ℂ] Hamiltonian.HighSectorSpace 2 =>
    R (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ)))
    (Kernel.Construction.cutoffTwoSectorReferenceInverse_physical e 0 he g hg hs Λ)
  change Hamiltonian.highEnergyEmbedding 0 2 (Cutoff.Inverse.twoSectorInverse e 0 he g hg hs Λ
    ((Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ)))) =
      Cutoff.Inverse.resolvent 2 e (-(0 : Fock.Momentum)) he Λ g hg hs
        (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ)) at hp
  rw [hp] at h
  have hv := congrArg (fun u : Hamiltonian.HighSectorSpace 2 => (u : Fock.Space)) h
  exact (Cutoff.Inverse.extendedResolvent_on_high 2 e (-(0 : Fock.Momentum)) he Λ g hg hs
    (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ))).trans hv

end WeakCoupling.GroundSource
