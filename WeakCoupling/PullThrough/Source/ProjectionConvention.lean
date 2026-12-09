module

public import WeakCoupling.PullThrough.Source.XField

/-!
# High-sector projections in the source formula

Particle-number projections preserve the required number domains. The X and Y auxiliary
operators follow the chosen projection convention, including removal of the vacuum
output of a discarded one-particle component.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Source

private theorem projectedInverse_absorb (n : ℕ)
    (R : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) (u : Fock.Space) :
    (R (Hamiltonian.highSectorProject n (Fock.highSectorProjection n u)) : Fock.Space) =
      (R (Hamiltonian.highSectorProject n u) : Fock.Space) := by
  have hp : Hamiltonian.highSectorProject n (Fock.highSectorProjection n u) = Hamiltonian.highSectorProject n u := by
    apply Subtype.ext
    exact congrArg (fun A : Fock.Space →L[ℂ] Fock.Space => A u)
      (Fock.highSectorProjection_idempotent n)
  rw [hp]

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem auxiliaryY_project (q : Fock.Momentum) (u : Fock.Space) :
    Resolvent.Auxiliary.y e q he g hg hs (Fock.highSectorProjection 1 u) = Resolvent.Auxiliary.y e q he g hg hs u :=
  projectedInverse_absorb 1 (Resolvent.Auxiliary.resolvent 1 e q he g hg hs) u

theorem x_project (P : Fock.Momentum) (u : Fock.Space) :
    Resolvent.Auxiliary.x e he g hg hs P (Fock.highSectorProjection 2 u) = Resolvent.Auxiliary.x e he g hg hs P u :=
  projectedInverse_absorb 2 (Resolvent.Auxiliary.resolvent 2 e (-P) he g hg hs) u

theorem cutoffAuxiliaryY_project (Λ : Analysis.PositiveCutoff) (q : Fock.Momentum) (u : Fock.Space) :
    Cutoff.Inverse.y e q he Λ g hg hs (Fock.highSectorProjection 1 u) = Cutoff.Inverse.y e q he Λ g hg hs u :=
  projectedInverse_absorb 1 (Cutoff.Inverse.resolvent 1 e q he Λ g hg hs) u

theorem cutoffX_project (Λ : Analysis.PositiveCutoff) (P : Fock.Momentum) (u : Fock.Space) :
    Cutoff.Inverse.x e he Λ g hg hs P (Fock.highSectorProjection 2 u) = Cutoff.Inverse.x e he Λ g hg hs P u :=
  projectedInverse_absorb 2 (Cutoff.Inverse.resolvent 2 e (-P) he Λ g hg hs) u

def projectedXNumber (P : Fock.Momentum) (z : Fock.NumberFormSpace) : Fock.NumberFormSpace :=
  xNumber e he g hg hs P (Hamiltonian.highSectorProject 2 (Fock.numberFormEmbedding z))

def projectedCutoffXNumber (Λ : Analysis.PositiveCutoff) (P : Fock.Momentum)
    (z : Fock.NumberFormSpace) : Fock.NumberFormSpace :=
  cutoffXNumber e he g hg hs Λ P (Hamiltonian.highSectorProject 2 (Fock.numberFormEmbedding z))

theorem projectedXNumber_physical (P : Fock.Momentum) (z : Fock.NumberFormSpace) :
    Fock.numberFormEmbedding (projectedXNumber e he g hg hs P z) =
      Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z) := by
  rw [projectedXNumber,xNumber_physical]
  exact x_project e he g hg hs P (Fock.numberFormEmbedding z)

theorem projectedCutoffXNumber_physical (Λ : Analysis.PositiveCutoff)
    (P : Fock.Momentum) (z : Fock.NumberFormSpace) :
    Fock.numberFormEmbedding (projectedCutoffXNumber e he g hg hs Λ P z) =
      Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z) := by
  rw [projectedCutoffXNumber,cutoffXNumber_physical]
  exact cutoffX_project e he g hg hs Λ P (Fock.numberFormEmbedding z)

theorem auxiliaryY_annihilation_projection (P : Fock.Momentum) (z : Fock.NumberFormSpace) :
    ∀ᵐ k ∂volume, Resolvent.Auxiliary.y e (k-P) he g hg hs
      (Fock.annihilationField (Fock.numberFormHighProjection 2 z) k) =
      Resolvent.Auxiliary.y e (k-P) he g hg hs (Fock.annihilationField z k) := by
  filter_upwards [Fock.annihilationField_highProjection_ae 1 z] with k hk
  rw [hk,auxiliaryY_project]

theorem projectedX_pull_through (P : Fock.Momentum) (z : Fock.NumberFormSpace) :
    ∀ᵐ k ∂volume, Fock.annihilationField (projectedXNumber e he g hg hs P z) k =
      Resolvent.Auxiliary.y e (k-P) he g hg hs (Fock.annihilationField z k - (Froehlich.Signed.formFactor g k : ℂ) •
        Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z)) := by
  have hz : Fock.numberFormEmbedding (Fock.numberFormHighProjection 2 z) ∈ Hamiltonian.HighSectorSpace 2 := by
    rw [Fock.numberFormEmbedding_highProjection]
    exact (Hamiltonian.highSectorProject 2 (Fock.numberFormEmbedding z)).property
  have hi : (⟨Fock.numberFormEmbedding (Fock.numberFormHighProjection 2 z),hz⟩ : Hamiltonian.HighSectorSpace 2) =
      Hamiltonian.highSectorProject 2 (Fock.numberFormEmbedding z) := Subtype.ext (Fock.numberFormEmbedding_highProjection 2 z)
  have hp := x_pull_through e he g hg hs P (Fock.numberFormHighProjection 2 z) hz
  rw [hi] at hp
  filter_upwards [hp,auxiliaryY_annihilation_projection e he g hg hs P z] with k hk ha
  rw [Fock.numberFormEmbedding_highProjection,x_project] at hk
  rw [map_sub,ha] at hk
  rw [map_sub]
  exact hk

theorem projectedCutoffX_pull_through (Λ : Analysis.PositiveCutoff)
    (P : Fock.Momentum) (z : Fock.NumberFormSpace) :
    ∀ᵐ k ∂volume, Fock.annihilationField (projectedCutoffXNumber e he g hg hs Λ P z) k =
      Cutoff.Inverse.y e (k-P) he Λ g hg hs (Fock.annihilationField z k - (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
        Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z)) := by
  have hz : Fock.numberFormEmbedding (Fock.numberFormHighProjection 2 z) ∈ Hamiltonian.HighSectorSpace 2 := by
    rw [Fock.numberFormEmbedding_highProjection]
    exact (Hamiltonian.highSectorProject 2 (Fock.numberFormEmbedding z)).property
  have hi : (⟨Fock.numberFormEmbedding (Fock.numberFormHighProjection 2 z),hz⟩ : Hamiltonian.HighSectorSpace 2) =
      Hamiltonian.highSectorProject 2 (Fock.numberFormEmbedding z) := Subtype.ext (Fock.numberFormEmbedding_highProjection 2 z)
  have hp := cutoffX_pull_through e he g hg hs Λ P (Fock.numberFormHighProjection 2 z) hz
  rw [hi] at hp
  filter_upwards [hp,Fock.annihilationField_highProjection_ae 1 z] with k hk ha
  rw [Fock.numberFormEmbedding_highProjection,cutoffX_project] at hk
  rw [map_sub,ha,cutoffAuxiliaryY_project] at hk
  rw [map_sub]
  exact hk

end WeakCoupling.PullThrough.Source
