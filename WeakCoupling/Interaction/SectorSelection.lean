module

public import WeakCoupling.Interaction.Limit

/-!
# Sector Selection

The field changes phonon number by one. This selection rule passes from cutoff
interactions to their norm limit.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction

theorem creationRestriction_sector_zero (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.creationRestriction f x 0 = 0 := by
  rw [Fock.Field.creationRestriction_apply,Fock.smearedCreation_zero]

theorem creationRestriction_sector_succ (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) (n : ℕ) :
    Fock.Field.creationRestriction f x (n+1) =
      Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n (Fock.numberFormEmbedding x n) := by
  rw [Fock.Field.creationRestriction_apply,Fock.smearedCreation_succ]
  rfl

theorem annihilationRestriction_sector (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) (n : ℕ) :
    Fock.Field.annihilationRestriction f x n =
      Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
        (Fock.numberFormEmbedding x (n+1)) := by
  rw [Fock.Field.annihilationRestriction_apply,Fock.smearedAnnihilation_apply]
  rfl

theorem fieldRestriction_sector_eq_zero (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace)
    (m n : ℕ) (v : Fock.Space) (hx : Fock.numberFormEmbedding x = _root_.Fock.sectorProjection m v)
    (hnm : n ≠ m+1) (hmn : m ≠ n+1) : Fock.Field.fieldRestriction f x n = 0 := by
  have hz (j : ℕ) (hj : j ≠ m) : Fock.numberFormEmbedding x j = 0 := by
    rw [hx,_root_.Fock.sectorProjection_apply]
    exact lp.single_apply_ne _ _ _ hj
  change Fock.Field.annihilationRestriction f x n + Fock.Field.creationRestriction f x n = 0
  rw [annihilationRestriction_sector,hz (n+1) (Ne.symm hmn),map_zero,zero_add]
  cases n with
  | zero => exact creationRestriction_sector_zero f x
  | succ n =>
    rw [creationRestriction_sector_succ,hz n (by omega),map_zero]

theorem cutoffForm_sector_selection (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (m n : ℕ) (w u : EnergySpace P) (hnm : n ≠ m+1) (hmn : m ≠ n+1) :
    cutoffForm g Λ hΛ P (Energy.sectorProjection P n w) (Energy.sectorProjection P m u) = 0 := by
  change ⟪Energy.embedding P (Energy.sectorProjection P n w),
    Fock.Field.fieldRestriction (cutoffFormFactorL2 g Λ hΛ)
      (Energy.numberCoordinates P (Energy.sectorProjection P m u))⟫_ℂ = 0
  rw [Energy.sectorProjection_intertwines,_root_.Fock.sectorProjection_apply,lp.inner_single_left]
  have hx : Fock.numberFormEmbedding (Energy.numberCoordinates P (Energy.sectorProjection P m u)) =
      _root_.Fock.sectorProjection m (Energy.embedding P u) := by
    rw [Energy.numberCoordinates_intertwines,Energy.sectorProjection_intertwines]
  rw [fieldRestriction_sector_eq_zero _ _ m n _ hx hnm hmn,inner_zero_right]

theorem form_sector_selection (g : ℝ) (P : Fock.Momentum) (m n : ℕ)
    (w u : EnergySpace P) (hnm : n ≠ m+1) (hmn : m ≠ n+1) :
    form g P (Energy.sectorProjection P n w) (Energy.sectorProjection P m u) = 0 :=
  Analysis.Forms.boundedForm_limit_entry_zero (cutoffForm_tendsto g P)
    (Energy.sectorProjection P n w) (Energy.sectorProjection P m u)
    (fun Λ => cutoffForm_sector_selection g Λ.val Λ.property P m n w u hnm hmn)

end WeakCoupling.Interaction
