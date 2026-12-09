module

public import WeakCoupling.GroundSource.Identity.CutoffFixedFields
public import WeakCoupling.Kernel.Construction.SourcePullThrough
public import WeakCoupling.Kernel.Construction.ScalarSymmetry
public import WeakCoupling.PullThrough.Source.ProjectionConvention

/-!
# Cancellation of the cutoff scalar source

The two fixed-source vector identities give the cutoff lambda cancellation. Testing on
their common almost-everywhere set reduces the cancellation to pointwise inner-product
algebra.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Identity

private theorem high_vacuum (z : Hamiltonian.HighSectorSpace 1) :
    ⟪Fock.vacuum,(z : Fock.Space)⟫_ℂ = 0 := by
  have h := congrArg (fun u : Fock.Space => u 0) ((Hamiltonian.highSector_mem_iff 1 z).mp z.property)
  have hz : (z : Fock.Space) 0 = 0 := by
    simpa only [Fock.highSectorProjection_apply,show ¬1 ≤ (0 : ℕ) by omega,ite_false] using h.symm
  have hzC : ((z : Fock.Space) 0 : ℂ) = (0 : ℂ) := by
    exact hz
  rw [←Fock.vacuumInclusion_one,Fock.vacuumInclusion_pairing]
  change inner ℂ (1 : ℂ) ((z : Fock.Space) 0 : ℂ) = 0
  rw [hzC,inner_zero_right]

private theorem fixed_scalar (v : ℝ) (f : ℂ)
    (hk z a r x y b : Fock.Space)
    (hh : ⟪hk,Fock.vacuum⟫_ℂ = 0) (hr : ⟪Fock.vacuum,r⟫_ℂ = 0)
    (hsource : a = (v : ℂ) • z) (hsplit : a = f • Fock.vacuum+r)
    (hpair : ⟪b,y⟫_ℂ = ⟪hk,r-(v : ℂ) • x⟫_ℂ) :
    (v : ℂ)*(⟪Fock.vacuum-hk,z⟫_ℂ+⟪hk,x⟫_ℂ) = f-⟪b,y⟫_ℂ := by
  have hfirst : (v : ℂ)*⟪Fock.vacuum-hk,z⟫_ℂ = f-⟪hk,r⟫_ℂ := by
    calc
      _ = ⟪Fock.vacuum-hk,a⟫_ℂ := by rw [hsource,inner_smul_right]
      _ = _ := by
        rw [hsplit,inner_add_right,inner_smul_right,inner_sub_left,inner_sub_left,
          GroundState.vacuum_inner_self,hh,hr]
        ring
  have hsecond := hpair
  rw [inner_sub_right,inner_smul_right] at hsecond
  rw [mul_add,hfirst,hsecond]
  ring

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem cutoff_X_source_high (Λ : Analysis.PositiveCutoff) :
    Cutoff.Inverse.x e he Λ g hg hs 0 (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) =
      (cutoffHighVector e he g hg hs Λ : Fock.Space) := by
  calc
    _ = Cutoff.Inverse.x e he Λ g hg hs 0
        (Fock.highSectorProjection 2 (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0)) :=
      (PullThrough.Source.cutoffX_project e he g hg hs Λ 0 _).symm
    _ = Cutoff.Inverse.x e he Λ g hg hs 0
        (Energy.embedding 0 (GroundSource.cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)) :=
      congrArg (Cutoff.Inverse.x e he Λ g hg hs 0) (GroundSource.cutoffHighEnergy_physical e he g hg hs Λ).symm
    _ = _ := (cutoffXHighVector_physical e he g hg hs Λ).symm

theorem cutoff_lambda_physical (Λ : Analysis.PositiveCutoff) (k : Fock.Momentum) :
    Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0 =
      ⟪Fock.vacuum-Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ k,
        Cutoff.Inverse.z e k he Λ g hg hs (Fock.vacuum-Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0)⟫_ℂ +
      ⟪Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ k,(cutoffHighVector e he g hg hs Λ : Fock.Space)⟫_ℂ := by
  simp only [Kernel.Construction.cutoffThresholdKernelJ,zero_add,add_zero]
  rw [cutoff_X_source_high]

theorem cutoff_lambda_cancellation (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume, (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0 =
      Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ) k -
        Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ) k := by
  filter_upwards [cutoff_fixed_field_set e he g hg hs Λ] with k hk
  obtain ⟨hsource,hhigh,hsplit,hsector,hadjoint⟩ := hk
  have hhv : ⟪Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ k,Fock.vacuum⟫_ℂ = 0 :=
    GroundState.highEnergyEmbedding_vacuum_orthogonal (-k) (Cutoff.Inverse.groundSourceSolution e k he g hg hs Λ)
  have hrv := high_vacuum
    (⟨Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k,hsector⟩ : Hamiltonian.HighSectorSpace 1)
  have hpair : ⟪Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property),
      Fock.annihilationField (cutoffXHighNumber e he g hg hs Λ) k⟫_ℂ =
      ⟪Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ k,
        Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k -
          (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • (cutoffHighVector e he g hg hs Λ : Fock.Space)⟫_ℂ := by
    rw [hhigh]
    have h := Kernel.Construction.cutoffExtendedResolvent_pairing 1 e k he Λ g hg hs
      (Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))
      (Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k -
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • (cutoffHighVector e he g hg hs Λ : Fock.Space))
    change ⟪_,Cutoff.Inverse.y e k he Λ g hg hs _⟫_ℂ =
      ⟪Cutoff.Inverse.y e k he Λ g hg hs (Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)),_⟫_ℂ at h
    rw [Kernel.Construction.cutoffThresholdSourceVector_eq_Y] at h
    exact h
  have h := fixed_scalar (Froehlich.Signed.cutoffFormFactor g Λ.val k)
    (Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ) k)
    (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ k)
    (Cutoff.Inverse.z e k he Λ g hg hs (Fock.vacuum-Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0))
    (Fock.annihilationField (PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ) k)
    (Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k)
    (cutoffHighVector e he g hg hs Λ : Fock.Space)
    (Fock.annihilationField (cutoffXHighNumber e he g hg hs Λ) k)
    (Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)) hhv hrv hsource hsplit hpair
  rw [←cutoff_lambda_physical,←hadjoint] at h
  exact h

end WeakCoupling.GroundSource.Identity
