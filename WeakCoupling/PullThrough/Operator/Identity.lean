module

public import WeakCoupling.PullThrough.Operator.GlobalLimit
public import WeakCoupling.PullThrough.Operator.GlobalCutoff
public import WeakCoupling.Resolvent.Auxiliary.Construction

/-!
# The operator pull-through identity

The compressed resolvent satisfies the annihilation pull-through identity in local
Bochner L². A single almost-everywhere vector identity supports all energy-space tests.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

def Identity (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  ∀ (m : ℕ) (hm : m+1 ≤ 2) (p : Fock.Momentum) (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)),
    Fock.numberFormEmbedding
      (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩) =
      (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) ∧
    (∀ (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (_hR : 0 ≤ R)
      (hKR : ∀ k ∈ K, ‖k‖ ≤ R),
      LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
        (Fock.annihilationField (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)) =
        (Hamiltonian.HighSectorSpace m).subtypeL.compLp
          (localSingularInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK
            (isBounded_of_norm_le K R hKR)
            (localSource m K F
              (Hamiltonian.highSectorProject m
                (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
              (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR)))) ∧
    (∀ᵐ k ∂volume, ∃ q : Hamiltonian.HighSectorSpace m,
      (q : Fock.Space) = Fock.annihilationField F k - (Froehlich.Signed.formFactor g k : ℂ) •
        (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) ∧
      Fock.annihilationField (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩) k =
        (Resolvent.Auxiliary.resolvent m e (p+k) he g hg hs q : Fock.Space)) ∧
    ∀ Λ : Analysis.PositiveCutoff,
      Fock.numberFormEmbedding (Fock.Annihilation.numberCoordinates (-p)
        (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)) =
        (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) ∧
      (∀ (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (_hR : 0 ≤ R)
        (_hKR : ∀ k ∈ K, ‖k‖ ≤ R),
        LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
          (Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
            (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩))) =
          (Hamiltonian.HighSectorSpace m).subtypeL.compLp
            (localCutoffInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK Λ
              (cutoffSource m e p he Λ g hg hs K F hF))) ∧
      (∀ᵐ k ∂volume, ∃ q : Hamiltonian.HighSectorSpace m,
        (q : Fock.Space) = Fock.annihilationField F k - (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
          (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) ∧
        Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
          (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)) k =
          (Cutoff.Inverse.resolvent m e (p+k) he Λ g hg hs q : Fock.Space))

theorem bounded_set_radius (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    ∃ R : ℝ, 0 < R ∧ ∀ k ∈ K, ‖k‖ ≤ R := by
  obtain ⟨R,hR,hsub⟩ := hK.subset_closedBall_lt 0 (0 : Fock.Momentum)
  refine ⟨R,hR,?_⟩
  intro k hk
  simpa only [Metric.mem_closedBall,dist_zero_right] using hsub hk

theorem pull_through_uniform (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    Identity e he g hg hs := by
  intro m hm p F hF
  refine ⟨numberVector_physical (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩,
    ?_,singular_global_source_domain m e p hm he g hg hs F hF,?_⟩
  · intro K hK R hR hKR
    exact singular_local m e p hm he g hg hs K hK R hR hKR F hF
  · intro Λ
    refine ⟨?_,?_,cutoff_global_source_domain m e p hm he Λ g hg hs F hF⟩
    · exact (Fock.Annihilation.numberCoordinates_embedding (-p) _).trans
        (cutoffAuxiliaryGraphCoordinate_physical (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)
    · intro K hK R hR hKR
      exact cutoff_local m e p hm he Λ g hg hs K hK R hR hKR F hF

theorem pull_through : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      Identity (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨s,hs,hGround⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨s,hs,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,hsmall,_⟩ := hGround g hgSmall
  exact ⟨he,hg,hsmall,pull_through_uniform _ he g hg hsmall⟩

end WeakCoupling.PullThrough.Operator
