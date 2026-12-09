module

public import WeakCoupling.PullThrough.Operator.GlobalLimit
public import WeakCoupling.PullThrough.Operator.GlobalCutoff
public import WeakCoupling.Cutoff.Inverse.Fields

/-!
# Auxiliary X and Y field identities

The regular-source pull-through formula is specialized to the X and Y auxiliary
operators. Both cutoff and singular formulas use representatives in the square-root-
number domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Source

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def xNumber (P : Fock.Momentum) (z : Hamiltonian.HighSectorSpace 2) : Fock.NumberFormSpace :=
  PullThrough.Operator.numberVector 2 e (-P) (by norm_num) he g hg hs z

def cutoffXNumber (Λ : Analysis.PositiveCutoff) (P : Fock.Momentum)
    (z : Hamiltonian.HighSectorSpace 2) : Fock.NumberFormSpace :=
  PullThrough.Operator.cutoffNumberVector 2 e (-P) (by norm_num) he g hg hs z Λ

theorem xNumber_physical (P : Fock.Momentum) (z : Hamiltonian.HighSectorSpace 2) :
    Fock.numberFormEmbedding (xNumber e he g hg hs P z) =
      Resolvent.Auxiliary.x e he g hg hs P (z : Fock.Space) := by
  rw [xNumber,PullThrough.Operator.numberVector_physical]
  exact (Resolvent.Auxiliary.extendedResolvent_on_high 2 e (-P) he g hg hs z).symm

theorem cutoffXNumber_physical (Λ : Analysis.PositiveCutoff)
    (P : Fock.Momentum) (z : Hamiltonian.HighSectorSpace 2) :
    Fock.numberFormEmbedding (cutoffXNumber e he g hg hs Λ P z) =
      Cutoff.Inverse.x e he Λ g hg hs P (z : Fock.Space) := by
  rw [cutoffXNumber,PullThrough.Operator.cutoffNumberVector_physical]
  exact (Cutoff.Inverse.extendedResolvent_on_high 2 e (-P) he Λ g hg hs z).symm

theorem x_pull_through (P : Fock.Momentum) (z : Fock.NumberFormSpace)
    (hz : Fock.numberFormEmbedding z ∈ Hamiltonian.HighSectorSpace 2) :
    ∀ᵐ k ∂volume, Fock.annihilationField (xNumber e he g hg hs P ⟨Fock.numberFormEmbedding z,hz⟩) k =
      Resolvent.Auxiliary.y e (k-P) he g hg hs
        (Fock.annihilationField z k - (Froehlich.Signed.formFactor g k : ℂ) •
          Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z)) := by
  have hpt := PullThrough.Operator.singular_global_source_domain 1 e (-P) (by norm_num) he g hg hs z hz
  filter_upwards [hpt] with k hk
  obtain ⟨q,hq,hout⟩ := hk
  have hx := (Resolvent.Auxiliary.extendedResolvent_on_high 2 e (-P) he g hg hs
    (⟨Fock.numberFormEmbedding z,hz⟩ : Hamiltonian.HighSectorSpace 2)).symm
  change (Resolvent.Auxiliary.resolvent 2 e (-P) he g hg hs ⟨Fock.numberFormEmbedding z,hz⟩ : Fock.Space) =
    Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z) at hx
  rw [hx] at hq
  calc
    _ = (Resolvent.Auxiliary.resolvent 1 e (-P+k) he g hg hs q : Fock.Space) := hout
    _ = Resolvent.Auxiliary.y e (-P+k) he g hg hs (q : Fock.Space) :=
      (Resolvent.Auxiliary.extendedResolvent_on_high 1 e (-P+k) he g hg hs q).symm
    _ = _ := by rw [hq,show -P+k=k-P by abel]

theorem cutoffX_pull_through (Λ : Analysis.PositiveCutoff) (P : Fock.Momentum)
    (z : Fock.NumberFormSpace) (hz : Fock.numberFormEmbedding z ∈ Hamiltonian.HighSectorSpace 2) :
    ∀ᵐ k ∂volume,
      Fock.annihilationField (cutoffXNumber e he g hg hs Λ P ⟨Fock.numberFormEmbedding z,hz⟩) k =
      Cutoff.Inverse.y e (k-P) he Λ g hg hs
        (Fock.annihilationField z k - (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
          Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z)) := by
  have hpt := PullThrough.Operator.cutoff_global_source_domain 1 e (-P) (by norm_num) he Λ g hg hs z hz
  filter_upwards [hpt] with k hk
  obtain ⟨q,hq,hout⟩ := hk
  rw [←PullThrough.Operator.cutoffNumberVector_eq_graph 2 e (-P) (by norm_num) he g hg hs
    (⟨Fock.numberFormEmbedding z,hz⟩ : Hamiltonian.HighSectorSpace 2) Λ] at hout
  have hx := (Cutoff.Inverse.extendedResolvent_on_high 2 e (-P) he Λ g hg hs
    (⟨Fock.numberFormEmbedding z,hz⟩ : Hamiltonian.HighSectorSpace 2)).symm
  change (Cutoff.Inverse.resolvent 2 e (-P) he Λ g hg hs ⟨Fock.numberFormEmbedding z,hz⟩ : Fock.Space) =
    Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z) at hx
  rw [hx] at hq
  calc
    _ = (Cutoff.Inverse.resolvent 1 e (-P+k) he Λ g hg hs q : Fock.Space) := hout
    _ = Cutoff.Inverse.y e (-P+k) he Λ g hg hs (q : Fock.Space) :=
      (Cutoff.Inverse.extendedResolvent_on_high 1 e (-P+k) he Λ g hg hs q).symm
    _ = _ := by rw [hq,show -P+k=k-P by abel]

end WeakCoupling.PullThrough.Source
