module

public import WeakCoupling.Kernel.Construction.FormCutoffCoupling
public import WeakCoupling.Cutoff.Inverse.CorrectionConvergence
public import WeakCoupling.Cutoff.Inverse.Fields

/-!
# The Schur correction as a physical pairing

The finite-cutoff Schur correction equals a pairing of creation vectors with the compressed physical resolvent. Adjoint identities connect the energy-space and Fock-space formulas.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

private theorem adjoint_triple_pairing {E H V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (j : E →L[ℂ] H) (Q : E →L[ℂ] E) (B : V →L[ℂ] E)
    (f h : V) (x y : H) (hf : B f = j.adjoint x) (hh : B h = j.adjoint y) :
    ⟪f,(B.adjoint.comp (Q.comp B)) h⟫_ℂ =
      ⟪x,(j.comp (Q.comp j.adjoint)) y⟫_ℂ := by
  change ⟪f,B.adjoint (Q (B h))⟫_ℂ = ⟪x,j (Q (j.adjoint y))⟫_ℂ
  rw [B.adjoint_inner_right,hf,hh,j.adjoint_inner_left]

variable (e : ℝ) (P : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem cutoffTwoSectorReferenceInverse_physical (Λ : Analysis.PositiveCutoff) :
    (Hamiltonian.highEnergyEmbedding P 2).comp
      ((Cutoff.Inverse.twoSectorInverse e P he g hg hs Λ).comp (Hamiltonian.highEnergyEmbedding P 2).adjoint) =
      Cutoff.Inverse.resolvent 2 e (-P) he Λ g hg hs := by
  have h := Cutoff.Inverse.compressedEnergyInverse_physical 2 e (-P) (by norm_num) he Λ g hg hs
  change (Hamiltonian.highEnergyEmbedding (-(-P)) 2).comp
    ((Cutoff.Inverse.energyInverse 2 e (-P) (by norm_num) he g hg hs Λ).comp
      (Hamiltonian.highEnergyEmbedding (-(-P)) 2).adjoint) =
    Cutoff.Inverse.resolvent 2 e (-P) he Λ g hg hs at h
  rw [neg_neg] at h
  simpa only [Cutoff.Inverse.twoSectorInverse] using h

theorem cutoffEnergySchurCorrection_creation_pairing (Λ : Analysis.PositiveCutoff)
    (f h : Energy.OneParticleSpace P) :
    ⟪f,Cutoff.Inverse.schurCorrection e P he g hg hs Λ h⟫_ℂ =
      ⟪(Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P f) : Fock.Space),
        Cutoff.Inverse.x e he Λ g hg hs P
          (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P h) : Fock.Space)⟫_ℂ := by
  have hp := adjoint_triple_pairing (Hamiltonian.highEnergyEmbedding P 2)
    (Cutoff.Inverse.twoSectorInverse e P he g hg hs Λ) (Cutoff.Inverse.coupling g P Λ) f h
    (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P f))
    (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P h))
    (cutoffTwoSectorCoupling_physicalLoad g P Λ f) (cutoffTwoSectorCoupling_physicalLoad g P Λ h)
  rw [cutoffTwoSectorReferenceInverse_physical] at hp
  change ⟪f,Cutoff.Inverse.schurCorrection e P he g hg hs Λ h⟫_ℂ = _ at hp
  calc
    _ = _ := hp
    _ = _ := congrArg (fun u : Fock.Space =>
      ⟪(Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P f) : Fock.Space),u⟫_ℂ)
      (Cutoff.Inverse.extendedResolvent_on_high 2 e (-P) he Λ g hg hs
        (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P h))).symm

end WeakCoupling.Kernel.Construction
