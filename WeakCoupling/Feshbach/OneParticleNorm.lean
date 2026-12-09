module

public import WeakCoupling.Feshbach.Coupling

/-!
# One Particle Norm

Exact isolated one-particle energy normalization, needed to identify its free form
without changing the graph norm.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem energyLift_norm_sq (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    ‖energyLift P f‖^2 = ‖f‖^2 + ‖Energy.oneParticleEmbedding P f‖^2 := by
  let g := Energy.isolatedToInherited P f
  let f0 : Fock.OneParticleSpace := MathPhys.WeightedL2.coordinates f
  let g0 : Fock.OneParticleSpace := MathPhys.WeightedL2.coordinates g
  let v : Fock.OneParticleSpace := Energy.oneParticleEmbedding P f
  have hf := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleWeight_measurable P) (Energy.oneParticleWeight_ge_one P) f
  have hg := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleInheritedWeight_measurable P) (Energy.oneParticleInheritedWeight_ge_one P) g
  change (fun k => (Energy.oneParticleWeight P k : ℂ)*v k) =ᵐ[volume] f0 at hf
  change (fun k => (Energy.oneParticleInheritedWeight P k : ℂ)*Energy.oneParticleInheritedEmbedding P g k) =ᵐ[volume] g0 at hg
  have he : Energy.oneParticleInheritedEmbedding P g = v := Energy.isolatedToInherited_intertwines P f
  rw [he] at hg
  have hw (k : Fock.Momentum) : Energy.oneParticleInheritedWeight P k ^ 2 = Energy.oneParticleWeight P k ^ 2+1 := by
    unfold Energy.oneParticleInheritedWeight Energy.oneParticleWeight
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  have hpoint : (fun k => ‖g0 k‖^2) =ᵐ[volume] (fun k => ‖f0 k‖^2+‖v k‖^2) := by
    filter_upwards [hf,hg] with k hfk hgk
    rw [← hfk,← hgk]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [hw]
    ring
  have hfint := (Lp.memLp f0).integrable_norm_pow (p := 2) (by norm_num)
  have hvint := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hn : ‖g0‖^2 = ‖f0‖^2+‖v‖^2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ) g0,MathPhys.L2.norm_sq (𝕜 := ℂ) f0,
      MathPhys.L2.norm_sq (𝕜 := ℂ) v]
    exact (integral_congr_ae hpoint).trans (integral_add hfint hvint)
  have hfn : ‖f0‖ = ‖f‖ := MathPhys.WeightedL2.coordinates.norm_map f
  have hgn : ‖g0‖ = ‖g‖ := MathPhys.WeightedL2.coordinates.norm_map g
  rw [hfn,hgn] at hn
  change ‖Energy.oneParticleInheritedFockLift P g‖^2 = _
  rw [Energy.oneParticleInheritedFockLift_norm]
  exact hn

theorem freeForm_onePhonon_diagonal (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Energy.Domains.freeForm P (energyLift P f) (energyLift P f) = (‖f‖^2 : ℂ) := by
  have h : ‖energyLift P f‖^2 - ‖Energy.embedding P (energyLift P f)‖^2 = ‖f‖^2 := by
    rw [energyLift_norm_sq,energyLift_physical,Fock.oneParticleInclusion_norm]
    ring
  rw [Energy.Domains.freeForm_apply,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  have hc := congrArg (algebraMap ℝ ℂ) h
  simpa only [map_sub,map_pow,Complex.coe_algebraMap] using hc

theorem freeForm_onePhonon (P : Fock.Momentum) (f h : Energy.OneParticleSpace P) :
    Energy.Domains.freeForm P (energyLift P f) (energyLift P h) = ⟪f,h⟫_ℂ := by
  let L := energyLift P
  let J := (Energy.embedding P).comp L
  let b : MathPhys.Form (Energy.OneParticleSpace P) :=
    Analysis.embeddingForm L - Analysis.embeddingForm J - innerₛₗ ℂ
  have hb : ∀ u v, b u v = star (b v u) := by
    intro u v
    change ⟪L u,L v⟫_ℂ - ⟪J u,J v⟫_ℂ - ⟪u,v⟫_ℂ =
      star (⟪L v,L u⟫_ℂ - ⟪J v,J u⟫_ℂ - ⟪v,u⟫_ℂ)
    simp only [star_sub,Complex.star_def,inner_conj_symm]
  have hd : ∀ u, ‖b u u‖ ≤ (0 : ℝ)*‖u‖^2 := by
    intro u
    change ‖Energy.Domains.freeForm P (energyLift P u) (energyLift P u) - ⟪u,u⟫_ℂ‖ ≤ _
    rw [freeForm_onePhonon_diagonal,inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    simp only [← RCLike.algebraMap_eq_ofReal,Complex.coe_algebraMap,Complex.ofReal_pow,sub_self,norm_zero,zero_mul,le_refl]
  have hbound := MathPhys.Form.norm_le_of_diagonal_bound b hb (show (0 : ℝ) ≤ 0 by norm_num) hd f h
  have hz : b f h = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hbound) (norm_nonneg _))
  change Energy.Domains.freeForm P (energyLift P f) (energyLift P h) - ⟪f,h⟫_ℂ = 0 at hz
  exact sub_eq_zero.mp hz

end WeakCoupling.Feshbach
