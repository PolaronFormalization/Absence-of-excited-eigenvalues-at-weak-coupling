module

public import WeakCoupling.PullThrough.Source.LocalSource

/-!
# The local identity for the singular source

The two sides of the cutoff form-source identity converge to local L² fields. Uniqueness
of the limit proves the local singular-source identity.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Source

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)
  (K : Set Fock.Momentum) (hK : MeasurableSet K)

theorem cutoff_pull_through_local (Λ : Analysis.PositiveCutoff) :
    LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
      (Fock.annihilationField (cutoffNumberVector e p he g hg hs Λ)) =
    (Hamiltonian.HighSectorSpace 0).subtypeL.compLp
      (PullThrough.Operator.localCutoffInverseField 0 e p (by norm_num) he g hg hs K hK Λ
        (localField K
          (Energy.embedding (-p) (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p)))
          (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
          ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K))) := by
  let S := localField K
    (Energy.embedding (-p) (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p)))
    (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
    ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K)
  let T := PullThrough.Operator.localCutoffInverseField 0 e p (by norm_num) he g hg hs K hK Λ S
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ K
      (Fock.annihilationField (cutoffNumberVector e p he g hg hs Λ)),
    (Hamiltonian.HighSectorSpace 0).subtypeL.coeFn_compLp T,
    PullThrough.Operator.localCutoffInverseField_ae 0 e p (by norm_num) he g hg hs K hK Λ S,
    localField_physical K
      (Energy.embedding (-p) (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p)))
      (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
      ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K),
    ae_restrict_of_ae (s := K) (cutoff_pull_through e p he g hg hs Λ),
    ae_restrict_of_ae (s := K) (Interaction.cutoffFormFactorL2_ae g Λ.val Λ.property)] with k hl hj ht hsource hp hv
  change (S k : Fock.Space) = _ at hsource
  rw [hv] at hsource
  rw [hl,hj,ht]
  rw [hp]
  change (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
    Cutoff.Inverse.z e (p+k) he Λ g hg hs _ =
      (Cutoff.Inverse.resolvent 0 e (p+k) he Λ g hg hs (S k) : Fock.Space)
  rw [←map_smul,←hsource]
  exact Cutoff.Inverse.extendedResolvent_on_high 0 e (p+k) he Λ g hg hs (S k)

theorem pullthrough_local (hKb : Bornology.IsBounded K)
    (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
      (Fock.annihilationField (numberVector e p he g hg hs)) =
    (Hamiltonian.HighSectorSpace 0).subtypeL.compLp
      (PullThrough.Operator.localSingularInverseField 0 e p (by norm_num) he g hg hs K hK hKb
        (localField K (Resolvent.Auxiliary.groundSourceVector e p he g hg hs)
          (fun k => (Froehlich.Signed.formFactor g k : ℂ))
          (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR))) := by
  have hl := ((LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K).continuous.tendsto _).comp
    (cutoffAnnihilation_tendsto e p he g hg hs)
  have hr := ((Hamiltonian.HighSectorSpace 0).subtypeL.compLpL 2 (volume.restrict K)).continuous.tendsto _
    |>.comp (PullThrough.Operator.localCutoffInverseField_tendsto_varying 0 e p (by norm_num) he g hg hs K hK hKb
      _ _ (cutoffLocalField_tendsto e p he g hg hs K hK R hKR))
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall (fun Λ => (cutoff_pull_through_local e p he g hg hs K hK Λ).symm)

end WeakCoupling.PullThrough.Source
