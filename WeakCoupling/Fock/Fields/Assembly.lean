module

public import WeakCoupling.Fock.Bochner.Coordinates

/-!
# Hilbert Sum

Assembly of Bochner L² fields with values in a countable Hilbert sum.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.Fock.Fields

abbrev SectorFieldSum := Fock.BochnerSectorSum (volume : Measure Fock.Momentum) Fock.Sector
abbrev FockField := Fock.BochnerFock (volume : Measure Fock.Momentum) Fock.Sector

abbrev assembleFields : SectorFieldSum ≃ₗᵢ[ℂ] FockField :=
  Fock.bochnerUnitary volume Fock.Sector

theorem assembleFields_ae (u : SectorFieldSum) :
    ∀ᵐ k, ∀ n, assembleFields u k n = u n k :=
  Fock.bochnerReconstruct_ae volume Fock.Sector u

theorem assembleFields_coordinate (u : SectorFieldSum) (n : ℕ) :
    Fock.bochnerCoordinate volume Fock.Sector n (assembleFields u) = u n :=
  Fock.bochnerCoordinate_reconstruct volume Fock.Sector u n

theorem assembleFields_norm_sq (u : SectorFieldSum) :
    ‖assembleFields u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
  rw [assembleFields.norm_map]
  exact Analysis.lp_norm_sq u

end WeakCoupling.Fock.Fields