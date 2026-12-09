module

public import WeakCoupling.GroundSource.HighInverse
public import WeakCoupling.GroundSource.CutoffInverse
public import WeakCoupling.GroundSource.Radial
public import WeakCoupling.GroundSource.Lambda
public import WeakCoupling.PullThrough.Source.Identity
public import WeakCoupling.Kernel.Construction.FormCorrectionGround

/-!
# Sector equations for the zero-momentum source

The zero-momentum source satisfies explicit one-particle and high-sector weak equations.
Cutoff approximations, inverse identities, and field identities are collected at the
same fixed energy.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

def SectorEquations (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  Energy.embedding 0 (energy e he g hg hs : EnergySpace 0) =
    Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs ∧
  Energy.oneParticleEmbedding 0 (oneEnergy e he g hg hs) =
    Fock.oneParticleExtraction (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs) ∧
  Energy.embedding 0 (highEnergy e he g hg hs : EnergySpace 0) =
    Fock.highSectorProjection 2 (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs) ∧
  (∀ f : Energy.OneParticleSpace 0,
    ⟪f,(1-(e : ℂ) • Feshbach.massOperator 0) (oneEnergy e he g hg hs) +
      (Feshbach.coupling g 0).adjoint (highEnergy e he g hg hs)⟫_ℂ =
      Energy.oneParticleSourceLoad g 0 f) ∧
  Feshbach.highOperator g 0 (e+1) (highEnergy e he g hg hs) +
    (Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs)) =
      -(Feshbach.coupling g 0 (oneEnergy e he g hg hs)) ∧
  Cutoff.Inverse.singularTwoSectorInverse e 0 he g hg hs
    ((Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs))) =
    -(highEnergy e he g hg hs)-responseEnergy e he g hg hs ∧
  Resolvent.Auxiliary.x e he g hg hs 0 (Energy.embedding 0 (highEnergy e he g hg hs : EnergySpace 0)) =
    -(Energy.embedding 0 (highEnergy e he g hg hs : EnergySpace 0))-
      Energy.embedding 0 (responseEnergy e he g hg hs : EnergySpace 0)

def CutoffEquations (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  ∀ Λ : Analysis.PositiveCutoff,
    Energy.embedding 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0) =
      Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0 ∧
    Energy.oneParticleEmbedding 0 (cutoffOneEnergy e he g hg hs Λ) =
      Fock.oneParticleExtraction (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) ∧
    Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) =
      Fock.highSectorProjection 2 (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) ∧
    (∀ f : Energy.OneParticleSpace 0,
      ⟪f,cutoffOneEnergy e he g hg hs Λ⟫_ℂ +
        ⟪f,(Cutoff.Inverse.coupling g 0 Λ).adjoint (cutoffHighEnergy e he g hg hs Λ)⟫_ℂ -
        (e : ℂ)*⟪Energy.oneParticleEmbedding 0 f,
          Energy.oneParticleEmbedding 0 (cutoffOneEnergy e he g hg hs Λ)⟫_ℂ =
        Energy.oneParticleCutoffSourceLoad g 0 Λ.val f) ∧
    (∀ w : Hamiltonian.HighEnergySpace 0 2,
      (Hamiltonian.form g 0 (some Λ)).form (w : EnergySpace 0)
          (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) -
        (e : ℂ)*⟪Energy.embedding 0 (w : EnergySpace 0),
          Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)⟫_ℂ =
        -⟪w,Cutoff.Inverse.coupling g 0 Λ (cutoffOneEnergy e he g hg hs Λ)⟫_ℂ) ∧
    Cutoff.Inverse.twoSectorInverse e 0 he g hg hs Λ
      ((Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (cutoffHighEnergy e he g hg hs Λ))) =
      -(cutoffHighEnergy e he g hg hs Λ)-cutoffResponseEnergy e he g hg hs Λ ∧
    Cutoff.Inverse.x e he Λ g hg hs 0
      (Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)) =
      -(Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0))-
        Energy.embedding 0 (cutoffResponseEnergy e he g hg hs Λ : EnergySpace 0)

def FieldIdentity (C : ℝ) (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  MemLp (fun k : Fock.Momentum => (‖k‖ : ℂ)*Energy.oneParticleEmbedding 0 (oneEnergy e he g hg hs) k) 2 volume ∧
  (radialVector e he g hg hs =ᵐ[volume]
    (fun k => (‖k‖ : ℂ)*Energy.oneParticleEmbedding 0 (oneEnergy e he g hg hs) k)) ∧
  Fock.numberFormEmbedding (numberVector e he g hg hs) = Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs ∧
  (∀ (K : Set Fock.Momentum) (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R),
    LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
      (Fock.annihilationField (numberVector e he g hg hs)) =
    (Hamiltonian.HighSectorSpace 0).subtypeL.compLp
      (PullThrough.Operator.localSingularInverseField 0 e 0 (by norm_num) he g hg hs K hK hKb
        (PullThrough.Source.localField K (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)
          (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR)))) ∧
  (∀ᵐ k ∂volume, Fock.annihilationField (numberVector e he g hg hs) k =
    (Froehlich.Signed.formFactor g k : ℂ) • Resolvent.Auxiliary.z e k he g hg hs
      (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)) ∧
  Continuous (lambda e he g hg hs) ∧
  (∀ k : Fock.Momentum, |lambda e he g hg hs k| ≤ C ∧
    (lambda e he g hg hs k : ℂ) =
      ⟪Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e k he g hg hs,
        Resolvent.Auxiliary.z e k he g hg hs (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)⟫_ℂ +
      ⟪Resolvent.Auxiliary.groundSourceVector e k he g hg hs,
        Resolvent.Auxiliary.x e he g hg hs 0 (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)⟫_ℂ) ∧
  Kernel.Regularity.constant e he g hg hs 0 = (1+e)⁻¹-lambda e he g hg hs 0 ∧
  ∀ k : Fock.Momentum, Kernel.Regularity.psi e he g hg hs 0 k =
    lambda e he g hg hs 0-lambda e he g hg hs k

def Equations (C : ℝ) (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  SectorEquations e he g hg hs ∧ CutoffEquations e he g hg hs ∧ FieldIdentity C e he g hg hs

theorem equations_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) (_hquarter : |g| ≤ 1/4)
      (_heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e) (_hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8),
      Equations C e he g hg hs := by
  obtain ⟨C,hC,hBound⟩ := lambda_uniform_bound
  refine ⟨C,hC,?_⟩
  intro e he g hg hs _hquarter _heLower _hquadratic
  refine ⟨?_,?_,?_⟩
  · exact ⟨energy_physical e he g hg hs,oneEnergy_physical e he g hg hs,
      highEnergy_physical e he g hg hs,one_equation e he g hg hs,
      high_shifted_equation e he g hg hs,
      high_inverse_energy e he g hg hs _hquarter _heLower _hquadratic,
      high_inverse_physical e he g hg hs _hquarter _heLower _hquadratic⟩
  · intro Λ
    exact ⟨cutoffEnergy_physical e he g hg hs Λ,
      cutoffOneEnergy_physical e he g hg hs Λ,cutoffHighEnergy_physical e he g hg hs Λ,
      cutoff_one_equation e he g hg hs Λ,cutoff_high_equation_test e he g hg hs Λ,
      cutoff_high_inverse_energy e he g hg hs Λ,cutoff_high_inverse_physical e he g hg hs Λ⟩
  · refine ⟨oneParticleRadial_memLp (oneEnergy e he g hg hs),radialVector_ae e he g hg hs,?_,
      zero_pull_through_local e he g hg hs,zero_pull_through e he g hg hs,
      lambda_continuous e he g hg hs,?_,kernelConstant_zero_lambda e he g hg hs,
      kernelPsi_zero_lambda e he g hg hs⟩
    · rw [numberVector_eq,PullThrough.Source.numberVector_physical]
    · intro k
      exact ⟨hBound e he g hg hs k,lambda_physical e he g hg hs k⟩

theorem equations : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2,
    ∃ _hquarter : |g| ≤ 1/4,
    ∃ _heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g 0),
    ∃ _hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8,
      Equations C (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨s,hs,hSmall⟩ := Kernel.Construction.ground_reference_smallness
  obtain ⟨C,hC,hUniform⟩ := equations_uniform
  refine ⟨s,hs,C,hC,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,haux,_hquarter,_heLower,_hquadratic⟩ := hSmall g hgSmall
  exact ⟨he,hg,haux,_hquarter,_heLower,_hquadratic,
    hUniform _ he g hg haux _hquarter _heLower _hquadratic⟩

end WeakCoupling.GroundSource
