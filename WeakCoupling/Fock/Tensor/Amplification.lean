module

public import WeakCoupling.Analysis.L2.Amplification
public import MathPhys.QFT.Fock.Symmetrization

/-!
# Amplifying symmetric sectors

The orthogonal projection onto a symmetric Fock sector acts pointwise on Bochner
L² functions. Product coordinates identify its range with the functions invariant
under permutations of the spectator momenta.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
open WeakCoupling.Analysis.L2

namespace WeakCoupling.Fock
instance sectorMeasure_sigmaFinite (n : ℕ) : SigmaFinite (Fock.sectorMeasure n) := by
  unfold Fock.sectorMeasure
  infer_instance

section SymmetricAmplification
variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)

def symmetricInclusion (n : ℕ) : (Fock.symmetricSector n) →ₗᵢ[ℂ] _root_.Fock.AmbientSector n :=
  (Fock.symmetricSector n).toSubmodule.subtypeₗᵢ

def symmetricProjection (n : ℕ) : _root_.Fock.AmbientSector n →L[ℂ] (Fock.symmetricSector n) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨Fock.symmetrizer n v,Fock.symmetrizer_mem n v⟩
      map_add' := fun u v => Subtype.ext (map_add (Fock.symmetrizer n) u v)
      map_smul' := fun c v => Subtype.ext (map_smul (Fock.symmetrizer n) c v) }
    1 (fun v => by simpa using Fock.symmetrizer_norm_le n v)

lemma amplifiedSymmetric_range (n : ℕ) (u : Lp (_root_.Fock.AmbientSector n) 2 μ) :
    (∃ v : Lp (Fock.symmetricSector n) 2 μ,
      amplify μ (symmetricInclusion n).toContinuousLinearMap v = u) ↔
      amplify μ (Fock.symmetrizer n) u = u := by
  constructor
  · rintro ⟨v,rfl⟩
    apply Lp.ext
    filter_upwards [amplify_ae μ (Fock.symmetrizer n) (amplify μ (symmetricInclusion n).toContinuousLinearMap v),
      amplify_ae μ (symmetricInclusion n).toContinuousLinearMap v] with y h₁ h₂
    rw [h₁,h₂]
    exact Fock.symmetrizer_of_fixed n (v y) (v y).property
  · intro hu
    refine ⟨amplify μ (symmetricProjection n) u,?_⟩
    apply Lp.ext
    filter_upwards [amplify_ae μ (symmetricInclusion n).toContinuousLinearMap (amplify μ (symmetricProjection n) u),
      amplify_ae μ (symmetricProjection n) u,amplify_ae μ (Fock.symmetrizer n) u] with y h₁ h₂ h₃
    rw [h₁,h₂]
    change Fock.symmetrizer n (u y) = u y
    rw [← h₃,hu]

lemma amplifiedSymmetric_fixed (n : ℕ) (u : Lp (_root_.Fock.AmbientSector n) 2 μ) :
    amplify μ (Fock.symmetrizer n) u = u ↔
      ∀ τ : Equiv.Perm (Fin n), amplify μ (Fock.permutation n τ).toContinuousLinearMap u = u := by
  constructor
  · intro hu τ
    apply Lp.ext
    filter_upwards [amplify_ae μ (Fock.symmetrizer n) u,
      amplify_ae μ (Fock.permutation n τ).toContinuousLinearMap u] with y hs hp
    rw [hu] at hs
    rw [hp]
    change Fock.permutation n τ (u y) = u y
    rw [hs]
    exact Fock.symmetrizer_fixed n τ (u y)
  · intro hu
    have hτ (τ : Equiv.Perm (Fin n)) : ∀ᵐ y ∂μ, Fock.permutation n τ (u y) = u y := by
      have h := amplify_ae μ (Fock.permutation n τ).toContinuousLinearMap u
      rw [hu τ] at h
      exact h.symm
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hτ,amplify_ae μ (Fock.symmetrizer n) u] with y hy hs
    rw [hs]
    exact Fock.symmetrizer_of_fixed n (u y) hy

lemma amplifiedSymmetric_norm (n : ℕ) (v : Lp (Fock.symmetricSector n) 2 μ) :
    ‖amplify μ (symmetricInclusion n).toContinuousLinearMap v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ),MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [amplify_ae μ (symmetricInclusion n).toContinuousLinearMap v] with y hy
  rw [hy]
  exact congrArg (fun r : ℝ => r^2) ((symmetricInclusion n).norm_map (v y))

variable [SigmaFinite μ]

def symmetricProductInclusion (n : ℕ) : Lp (Fock.symmetricSector n) 2 μ →ₗᵢ[ℂ]
    Lp ℂ 2 (μ.prod (Fock.sectorMeasure n)) :=
  (productUnitary μ (Fock.sectorMeasure n)).toLinearIsometry.comp
    { toLinearMap := (amplify μ (symmetricInclusion n).toContinuousLinearMap).toLinearMap
      norm_map' := amplifiedSymmetric_norm μ n }

def productPermutation (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    Lp ℂ 2 (μ.prod (Fock.sectorMeasure n)) →L[ℂ] Lp ℂ 2 (μ.prod (Fock.sectorMeasure n)) :=
  spectatorPullback μ (Fock.sectorMeasure n) (Fock.permute n τ) (Fock.permute_preserving n τ)

lemma productPermutation_ae (n : ℕ) (τ : Equiv.Perm (Fin n))
    (v : Lp ℂ 2 (μ.prod (Fock.sectorMeasure n))) :
    productPermutation μ n τ v =ᵐ[μ.prod (Fock.sectorMeasure n)]
      fun p => v (p.1,fun i => p.2 (τ i)) := by
  simpa only [productPermutation,Fock.permute_eq] using
    spectatorPullback_ae μ (Fock.sectorMeasure n) (Fock.permute n τ) (Fock.permute_preserving n τ) v

set_option maxHeartbeats 800000 in
lemma symmetricProduct_range (n : ℕ) (v : Lp ℂ 2 (μ.prod (Fock.sectorMeasure n))) :
    v ∈ Set.range (symmetricProductInclusion μ n) ↔ ∀ τ : Equiv.Perm (Fin n), productPermutation μ n τ v = v := by
  let U := productUnitary (E := ℂ) μ (Fock.sectorMeasure n)
  have hperm (τ : Equiv.Perm (Fin n)) (u : Lp (_root_.Fock.AmbientSector n) 2 μ) :
      U (amplify μ (Fock.permutation n τ).toContinuousLinearMap u) = productPermutation μ n τ (U u) :=
    productUnitary_spectator μ (Fock.sectorMeasure n) (Fock.permute n τ) (Fock.permute_preserving n τ) u
  constructor
  · rintro ⟨w,rfl⟩ τ
    change productPermutation μ n τ (U (amplify μ (symmetricInclusion n).toContinuousLinearMap w)) =
      U (amplify μ (symmetricInclusion n).toContinuousLinearMap w)
    rw [← hperm]
    have hf := (amplifiedSymmetric_range μ n _).mp ⟨w,rfl⟩
    rw [(amplifiedSymmetric_fixed μ n _).mp hf τ]
  · intro hv
    have hf : amplify μ (Fock.symmetrizer n) (U.symm v) = U.symm v := by
      apply (amplifiedSymmetric_fixed μ n _).mpr
      intro τ
      apply U.injective
      rw [hperm,LinearIsometryEquiv.apply_symm_apply,hv τ]
    obtain ⟨w,hw⟩ := (amplifiedSymmetric_range μ n _).mpr hf
    refine ⟨w,?_⟩
    change U (amplify μ (symmetricInclusion n).toContinuousLinearMap w) = v
    rw [hw,LinearIsometryEquiv.apply_symm_apply]

end SymmetricAmplification

end WeakCoupling.Fock
