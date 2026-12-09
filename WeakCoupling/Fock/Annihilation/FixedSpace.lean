module

public import WeakCoupling.Fock.Annihilation.FixedRepresentatives

/-!
# Reconstruction in the fixed energy space

Projecting the fixed-energy sections onto symmetric sectors preserves their physical
action and bounds. The sector sum reconstructs a Bochner L² field valued in the fiber
energy space at zero.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Classical
namespace WeakCoupling.Fock.Annihilation

section FixedSet
variable (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
  (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

def fixedSectorField (x : Energy.GraphSpace P) (n : ℕ) :
    Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum) :=
  Analysis.L2.amplify volume (Fock.Currying.symmetricProjection n)
    (fixedAmbientSectorField P K hK R hR hKR x n)

theorem fixedSectorField_physical (x : Energy.GraphSpace P) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Energy.physicalSector n (fixedSectorField P K hK R hR hKR x n k) =
        fixedAmbientSectorField P K hK R hR hKR x n k := by
  filter_upwards [Analysis.L2.amplify_ae volume (Fock.Currying.symmetricProjection n)
    (fixedAmbientSectorField P K hK R hR hKR x n),
    fixedAmbientSectorField_physical P K hK R hR hKR x] with k hk hp
  have hs := weightedPhysical_symmetric 0 n
    ((K.indicator (Fock.annihilationField (numberCoordinates P x)) k) n) _ (hp n)
  rw [show fixedSectorField P K hK R hR hKR x n k =
    Fock.Currying.symmetricProjection n (fixedAmbientSectorField P K hK R hR hKR x n k) from hk]
  exact symmetric_sliceProjection_physical n _ hs

theorem fixedSectorField_bound (x : Energy.GraphSpace P) (n : ℕ) :
    ‖fixedSectorField P K hK R hR hKR x n‖ ≤
      fixedFieldConstant P R * ‖movingAmbientSectorField P x n‖ := by
  have h : ‖fixedSectorField P K hK R hR hKR x n‖ ≤
      ‖fixedAmbientSectorField P K hK R hR hKR x n‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Analysis.L2.amplify_ae volume (Fock.Currying.symmetricProjection n)
      (fixedAmbientSectorField P K hK R hR hKR x n)] with k hk
    rw [show fixedSectorField P K hK R hR hKR x n k = _ from hk]
    exact Fock.Currying.symmetricProjection_norm_le n _
  have hb := fixedProductClass_norm P K hK R hR hKR x n
  have hf : ‖fixedAmbientSectorField P K hK R hR hKR x n‖ =
      ‖fixedProductClass P K hK R hR hKR x n‖ :=
    (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).symm.norm_map _
  have hm : ‖movingAmbientSectorField P x n‖ = ‖movingProductClass P x n‖ :=
    (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).symm.norm_map _
  rw [hf] at h
  exact h.trans (by simpa only [hm] using hb)

def fixedSectorSum (x : Energy.GraphSpace P) :
    Fock.BochnerSectorSum (volume : Measure Fock.Momentum) Fock.Sector := by
  have hb : Summable (fun n => (fixedFieldConstant P R * ‖movingAmbientSectorField P x n‖)^2) := by
    simpa only [mul_pow] using (movingAmbientSectorFields_summable P x).mul_left (fixedFieldConstant P R ^ 2)
  exact ⟨fun n => fixedSectorField P K hK R hR hKR x n,
    Analysis.dominated_memℓp hb (fixedSectorField_bound P K hK R hR hKR x)⟩

def fixedField (x : Energy.GraphSpace P) : Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.bochnerUnitary volume Fock.Sector (fixedSectorSum P K hK R hR hKR x)

def fixedEnergyField (x : Energy.GraphSpace P) : Lp (EnergySpace 0) 2 (volume : Measure Fock.Momentum) :=
  ((Froehlich.Fiber.energyCoordinates 0).symm.toLinearIsometry.toContinuousLinearMap).compLp
    (fixedField P K hK R hR hKR x)

end FixedSet
end WeakCoupling.Fock.Annihilation
