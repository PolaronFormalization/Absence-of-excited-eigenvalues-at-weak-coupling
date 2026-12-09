module

public import WeakCoupling.Cutoff.Inverse
public import WeakCoupling.Interaction.Transport

/-!
# Cutoff forms in a fixed reference space

The cutoff and singular compressed forms have bounded operator representatives in one
common energy space. Their difference is identified by its sesquilinear pairing with the
interaction tail.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Convergence

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ)

def formOperator (Λ : Analysis.PositiveCutoff) :
    Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n :=
  (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n).adjoint.comp
    ((Cutoff.Inverse.compressedEnergyOperator n e p hn he Λ g).comp (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n))

def singularFormOperator : Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n :=
  (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n).adjoint.comp
    ((Resolvent.Auxiliary.compressedEnergyOperator n e p hn he g).comp (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n))

theorem formOperator_spec (Λ : Analysis.PositiveCutoff) (w u : Hamiltonian.HighEnergySpace (-p0) n) :
    ⟪w,formOperator n e p0 p hn he g Λ u⟫_ℂ =
      (Hamiltonian.compressedForm g (-p) n (some Λ)).form
        (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n w) (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n u) -
      ((e-1+(n : ℝ) : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-p0) n w,Hamiltonian.highEnergyEmbedding (-p0) n u⟫_ℂ := by
  change ⟪w,(Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n).adjoint _⟫_ℂ = _
  rw [(Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n).adjoint_inner_right]
  have hs := Cutoff.Inverse.compressedEnergyOperator_spec n e p hn he Λ g
    (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n w) (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n u)
  simpa only [Cutoff.Inverse.highEnergyCoordinateChange_physical] using! hs

theorem singularFormOperator_spec (w u : Hamiltonian.HighEnergySpace (-p0) n) :
    ⟪w,singularFormOperator n e p0 p hn he g u⟫_ℂ =
      (Hamiltonian.compressedForm g (-p) n none).form
        (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n w) (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n u) -
      ((e-1+(n : ℝ) : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-p0) n w,Hamiltonian.highEnergyEmbedding (-p0) n u⟫_ℂ := by
  change ⟪w,(Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n).adjoint _⟫_ℂ = _
  rw [(Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n).adjoint_inner_right]
  have hs := Resolvent.Auxiliary.compressedEnergyOperator_spec n e p hn he g
    (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n w) (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n u)
  simpa only [Cutoff.Inverse.highEnergyCoordinateChange_physical] using! hs

theorem formOperator_difference_inner (Λ : Analysis.PositiveCutoff) (w u : Hamiltonian.HighEnergySpace (-p0) n) :
    ⟪w,(formOperator n e p0 p hn he g Λ-singularFormOperator n e p0 p hn he g) u⟫_ℂ =
      Interaction.cutoffForm g Λ.val Λ.property (-p0) w u-Interaction.form g (-p0) w u := by
  change ⟪w,formOperator n e p0 p hn he g Λ u-singularFormOperator n e p0 p hn he g u⟫_ℂ = _
  rw [inner_sub_right,formOperator_spec,singularFormOperator_spec]
  change (Hamiltonian.form g (-p) (some Λ)).form
    (Energy.coordinateChange (-p) (-p0) (w : EnergySpace (-p0)))
    (Energy.coordinateChange (-p) (-p0) (u : EnergySpace (-p0))) - _ -
    ((Hamiltonian.form g (-p) none).form
      (Energy.coordinateChange (-p) (-p0) (w : EnergySpace (-p0)))
      (Energy.coordinateChange (-p) (-p0) (u : EnergySpace (-p0))) - _) = _
  rw [Hamiltonian.form_cutoff_apply,Hamiltonian.form_singular_apply,Interaction.cutoffForm_change,Interaction.form_change]
  ring

end WeakCoupling.Cutoff.Convergence
