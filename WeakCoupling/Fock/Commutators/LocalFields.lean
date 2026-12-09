module

public import WeakCoupling.Fock.Commutators.Momentum
public import WeakCoupling.Analysis.Fields.Operators
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local Bochner fields for number and momentum

Number and momentum actions on annihilation sections are represented by Bochner L²
fields. Restricting the external momentum to a bounded set controls the scalar momentum
factor and yields the required almost-everywhere operator graphs.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def numberActionField (u : Fock.Core.domain) : Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.annihilationField (Fock.Core.numberLift (coreNumberAction u)) - Fock.annihilationField (Fock.Core.numberLift u)

theorem numberActionField_graph (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,numberActionField u k) ∈ Fock.number.graph := by
  filter_upwards [annihilationField_number_graph u,
    Lp.coeFn_sub (Fock.annihilationField (Fock.Core.numberLift (coreNumberAction u)))
      (Fock.annihilationField (Fock.Core.numberLift u))] with k hk hsub
  have he : numberActionField u k = Fock.annihilationField (Fock.Core.numberLift (coreNumberAction u)) k -
      Fock.annihilationField (Fock.Core.numberLift u) k := hsub
  rwa [he]

def restrictedCoreField (K : Set Fock.Momentum) (u : Fock.Core.domain) :
    Lp Fock.Space 2 ((volume : Measure Fock.Momentum).restrict K) :=
  LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K (Fock.annihilationField (Fock.Core.numberLift u))

theorem restrictedCoreField_ae (K : Set Fock.Momentum) (u : Fock.Core.domain) :
    restrictedCoreField K u =ᵐ[volume.restrict K] Fock.annihilationField (Fock.Core.numberLift u) :=
  LpToLpRestrictCLM_coeFn ℂ K (Fock.annihilationField (Fock.Core.numberLift u))

def momentumScalarOperator (a : Fin 3) (k : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  (k a : ℂ) • ContinuousLinearMap.id ℂ Fock.Space

theorem momentumScalarOperator_continuous (a : Fin 3) : Continuous (momentumScalarOperator a) :=
  (Complex.continuous_ofReal.comp (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) a)).smul continuous_const

theorem momentumScalarOperator_bound (a : Fin 3) (K : Set Fock.Momentum) (R : ℝ)
    (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (k : Fock.Momentum) (hk : k ∈ K) :
    ‖momentumScalarOperator a k‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro z
  change ‖(k a : ℂ) • z‖ ≤ R * ‖z‖
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k a).trans (hKR k hk)) (norm_nonneg z)

section Local
variable (a : Fin 3) (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ)
  (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

def localMomentumScalarField (u : Fock.Core.domain) : Lp Fock.Space 2 (volume.restrict K) :=
  Analysis.Fields.continuousOperatorFieldAction K hK (momentumScalarOperator a)
    (momentumScalarOperator_continuous a).continuousOn R (momentumScalarOperator_bound a K R hR hKR)
      (restrictedCoreField K u)

theorem localMomentumScalarField_ae (u : Fock.Core.domain) :
    localMomentumScalarField a K hK R hR hKR u =ᵐ[volume.restrict K]
      (fun k => (k a : ℂ) • Fock.annihilationField (Fock.Core.numberLift u) k) := by
  have h := Analysis.Fields.continuousOperatorFieldAction_ae K hK (momentumScalarOperator a)
    (momentumScalarOperator_continuous a).continuousOn R (momentumScalarOperator_bound a K R hR hKR)
      (restrictedCoreField K u)
  filter_upwards [h,restrictedCoreField_ae K u] with k hk hu
  have he : localMomentumScalarField a K hK R hR hKR u k = momentumScalarOperator a k (restrictedCoreField K u k) := hk
  change localMomentumScalarField a K hK R hR hKR u k = (k a : ℂ) • Fock.annihilationField (Fock.Core.numberLift u) k
  exact he.trans (congrArg (fun z : Fock.Space => (k a : ℂ) • z) hu)

theorem localMomentumScalarField_norm (u : Fock.Core.domain) :
    ‖localMomentumScalarField a K hK R hR hKR u‖ ≤ R * ‖restrictedCoreField K u‖ :=
  Analysis.Fields.continuousOperatorFieldAction_norm K hK (momentumScalarOperator a)
    (momentumScalarOperator_continuous a).continuousOn R (momentumScalarOperator_bound a K R hR hKR)
      (restrictedCoreField K u)

def localMomentumActionField (u : Fock.Core.domain) : Lp Fock.Space 2 (volume.restrict K) :=
  restrictedCoreField K (coreMomentumAction a u) - localMomentumScalarField a K hK R hR hKR u

theorem localMomentumActionField_ae (u : Fock.Core.domain) :
    localMomentumActionField a K hK R hR hKR u =ᵐ[volume.restrict K]
      (fun k => Fock.annihilationField (Fock.Core.numberLift (coreMomentumAction a u)) k -
        (k a : ℂ) • Fock.annihilationField (Fock.Core.numberLift u) k) := by
  filter_upwards [Lp.coeFn_sub (restrictedCoreField K (coreMomentumAction a u))
    (localMomentumScalarField a K hK R hR hKR u),restrictedCoreField_ae K (coreMomentumAction a u),
    localMomentumScalarField_ae a K hK R hR hKR u] with k hsub hfirst hsecond
  have he : localMomentumActionField a K hK R hR hKR u k =
      restrictedCoreField K (coreMomentumAction a u) k - localMomentumScalarField a K hK R hR hKR u k := hsub
  exact he.trans (congrArg₂ (fun x y : Fock.Space => x-y) hfirst hsecond)

theorem localMomentumActionField_graph (u : Fock.Core.domain) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (restrictedCoreField K u k,localMomentumActionField a K hK R hR hKR u k) ∈
        (Energy.Domains.multiplier (fun n Q => Fock.sectorMomentum n Q a)).graph := by
  filter_upwards [ae_restrict_of_ae (annihilationField_momentum_graph a u),restrictedCoreField_ae K u,
    localMomentumActionField_ae a K hK R hR hKR u] with k hk hfirst hsecond
  rwa [hfirst,hsecond]

end Local
end WeakCoupling.Fock.Commutators
