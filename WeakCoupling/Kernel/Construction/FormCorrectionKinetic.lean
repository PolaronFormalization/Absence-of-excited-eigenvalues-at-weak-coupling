module

public import WeakCoupling.Energy.OneParticle
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The free term on the one-particle sector

The isolated one-particle free form is expressed as an absolutely convergent weighted integral. The identity is sesquilinear and holds on the full one-particle energy domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

private theorem weightedScalarInner_sub (a e t : ℝ) (ha : a^2=1+t) (x y : ℂ) :
    ⟪(a : ℂ)*x,(a : ℂ)*y⟫_ℂ - ((1+e : ℝ) : ℂ)*⟪x,y⟫_ℂ =
      ((t-e : ℝ) : ℂ)*(starRingEnd ℂ x)*y := by
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  have hc : (a : ℂ)^2=((1+t : ℝ) : ℂ) := by exact_mod_cast ha
  calc
    _ = ((a : ℂ)^2-((1+e : ℝ) : ℂ))*(starRingEnd ℂ x)*y := by ring
    _ = _ := by rw [hc]; push_cast; ring

theorem oneParticle_threshold_free_integral (e : ℝ) (P : Fock.Momentum)
    (f h : Energy.OneParticleSpace P) :
    Integrable (fun k : Fock.Momentum => ((‖k-P‖^2-e : ℝ) : ℂ) *
      (starRingEnd ℂ (Energy.oneParticleEmbedding P f k)) * Energy.oneParticleEmbedding P h k) volume ∧
    ⟪f,h⟫_ℂ - ((1+e : ℝ) : ℂ)*⟪Energy.oneParticleEmbedding P f,Energy.oneParticleEmbedding P h⟫_ℂ =
      ∫ k : Fock.Momentum, ((‖k-P‖^2-e : ℝ) : ℂ) *
        (starRingEnd ℂ (Energy.oneParticleEmbedding P f k)) * Energy.oneParticleEmbedding P h k := by
  let F := Energy.oneParticleEmbedding P f
  let H := Energy.oneParticleEmbedding P h
  let fc : Fock.OneParticleSpace := MathPhys.WeightedL2.coordinates f
  let hc : Fock.OneParticleSpace := MathPhys.WeightedL2.coordinates h
  have hf := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleWeight_measurable P) (Energy.oneParticleWeight_ge_one P) f
  have hh := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleWeight_measurable P) (Energy.oneParticleWeight_ge_one P) h
  change (fun k => (Energy.oneParticleWeight P k : ℂ)*F k) =ᵐ[volume] fc at hf
  change (fun k => (Energy.oneParticleWeight P k : ℂ)*H k) =ᵐ[volume] hc at hh
  have hpoint : (fun k => ⟪fc k,hc k⟫_ℂ - ((1+e : ℝ) : ℂ)*⟪F k,H k⟫_ℂ) =ᵐ[volume]
      (fun k => ((‖k-P‖^2-e : ℝ) : ℂ)*(starRingEnd ℂ (F k))*H k) := by
    filter_upwards [hf,hh] with k hfk hhk
    rw [←hfk,←hhk]
    have hw : Energy.oneParticleWeight P k ^ 2 = 1+‖k-P‖^2 := by
      exact Real.sq_sqrt (by positivity)
    exact weightedScalarInner_sub (Energy.oneParticleWeight P k) e (‖k-P‖^2) hw (F k) (H k)
  have hci := L2.integrable_inner (𝕜 := ℂ) fc hc
  have hpi := L2.integrable_inner (𝕜 := ℂ) F H
  refine ⟨(hci.sub (hpi.const_mul ((1+e : ℝ) : ℂ))).congr hpoint,?_⟩
  have hpair : ⟪f,h⟫_ℂ = ⟪fc,hc⟫_ℂ :=
    (MathPhys.WeightedL2.coordinates.inner_map_map f h).symm
  rw [hpair,L2.inner_def,L2.inner_def,←integral_const_mul]
  exact (integral_sub hci (hpi.const_mul ((1+e : ℝ) : ℂ))).symm.trans (integral_congr_ae hpoint)

end WeakCoupling.Kernel.Construction
