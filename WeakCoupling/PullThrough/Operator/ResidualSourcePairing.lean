module

public import WeakCoupling.PullThrough.Operator.Residual
public import WeakCoupling.PullThrough.Operator.CoreLocalAdjoint
public import WeakCoupling.PullThrough.Operator.CoreFormTesting
public import WeakCoupling.PullThrough.Operator.CoreLimit
public import WeakCoupling.PullThrough.Operator.GraphActionSource

/-!
# Pairings of the residual source

Testing the local dual source by a complex scalar function and a high-energy core vector
gives the physical source pairing from the graph limit. The equality identifies the
source term of the residual.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem cutoffLocalDualSource_test (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) (w : highEnergyTestCore 0 m)
    (chi : Lp ℂ 2 (volume.restrict K)) :
    localL2TestFunctional K chi w.val (cutoffLocalDualSource m e p he Λ g hg hs K F hF) =
      cutoffGraphTestRHS g (-p) (m+1) Λ e K hK chi (coreTest m w)
        (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩) := by
  let W := coreTest m w
  let WN := Fock.Core.numberLift W
  let U := cutoffVector m e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩
  let x := cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩
  let c : ℂ := ⟪(W : Fock.Space),(U : Fock.Space)⟫_ℂ
  have hW : Fock.numberFormEmbedding WN = (W : Fock.Space) := Fock.Core.numberLift_embedding W
  have hCreate := localCreation_source_test K hK chi WN F
  have hfirst : Integrable (fun k => (starRingEnd ℂ) (chi k)*
      ⟪(W : Fock.Space),Fock.annihilationField F k⟫_ℂ) (volume.restrict K) := by
    simpa only [hW] using hCreate.1
  have htailG : Integrable (fun k => ((starRingEnd ℂ) (localScalarTestExtension K hK chi k)*
      Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*c) volume := by
    simpa only [RCLike.inner_apply'] using
      (L2.integrable_inner (𝕜 := ℂ) (localScalarTestExtension K hK chi)
        (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).mul_const c
  have htailAE : (fun k => ((starRingEnd ℂ) (localScalarTestExtension K hK chi k)*
      Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*c) =ᵐ[volume.restrict K]
      (fun k => ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*c) := by
    filter_upwards [localScalarTestExtension_restrict_ae K hK chi] with k hk
    rw [hk]
  have htail : Integrable (fun k => ((starRingEnd ℂ) (chi k)*
      Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*c) (volume.restrict K) :=
    htailG.restrict.congr htailAE
  have hRHS : cutoffGraphTestRHS g (-p) (m+1) Λ e K hK chi W x =
      ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) WN,Fock.numberFormEmbedding F⟫_ℂ -
        ∫ k in K, ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*c := by
    change ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) WN,
      cutoffShiftFreeGraphAction g (-p) (m+1) Λ e x⟫_ℂ -
      (∫ k in K, (starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*
        ⟪(W : Fock.Space),Energy.graphEmbedding (-p) x⟫_ℂ = _
    rw [cutoffShiftFreeGraphAction_resolvent,cutoffAuxiliaryGraphCoordinate_physical,integral_mul_const]
    rfl
  rw [hRHS,localL2TestFunctional_integral]
  have hp := localDualSource_pairing m K F hF U
    (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
    ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K)
  calc
    _ = ∫ k in K, ((starRingEnd ℂ) (chi k)*⟪(W : Fock.Space),Fock.annihilationField F k⟫_ℂ -
        ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)*c) := by
      apply integral_congr_ae
      filter_upwards [hp] with k hk
      change (starRingEnd ℂ) (chi k)*⟪w.val,
        localDualSource m K F U (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
          ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K) k⟫_ℂ = _
      rw [hk w.val,inner_sub_right,inner_smul_right]
      change (starRingEnd ℂ) (chi k)*(⟪(W : Fock.Space),Fock.annihilationField F k⟫_ℂ -
        Interaction.cutoffFormFactorL2 g Λ.val Λ.property k*c) = _
      ring
    _ = _ := by
      rw [integral_sub hfirst htail]
      rw [←hW]
      rw [hCreate.2]

end WeakCoupling.PullThrough.Operator
