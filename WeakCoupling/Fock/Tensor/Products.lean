module

public import MathPhys
public import WeakCoupling.Analysis.L2.Amplification
public import WeakCoupling.Fock.CoordinateMaps
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Symmetric product tensors

Symmetric products of one-particle wavefunctions form a dense family of finite-particle vectors. Their explicit creation and annihilation formulas support the commutator and pull-through arguments.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

def rawTensorRep (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) (k : _root_.Fock.Configuration n) : ℂ := ∏ i, f i (k i)

lemma rawTensorRep_strong (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) : StronglyMeasurable (rawTensorRep n f) := by
  apply Finset.stronglyMeasurable_fun_prod
  intro i _
  exact (Lp.stronglyMeasurable (f i)).comp_measurable (measurable_pi_apply i)

lemma rawTensorRep_memLp (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) :
    MemLp (rawTensorRep n f) 2 (Fock.sectorMeasure n) := by
  apply (memLp_two_iff_integrable_sq_norm (rawTensorRep_strong n f).aestronglyMeasurable).mpr
  have hi := Integrable.fintype_prod (fun i =>
    (Lp.memLp (f i)).integrable_norm_pow (p := 2) (by norm_num))
  apply hi.congr
  exact Eventually.of_forall (fun k => by simp [rawTensorRep,norm_prod,Finset.prod_pow])

def rawTensor (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) : _root_.Fock.AmbientSector n := (rawTensorRep_memLp n f).toLp _

lemma rawTensor_ae (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) :
    rawTensor n f =ᵐ[Fock.sectorMeasure n] rawTensorRep n f := MemLp.coeFn_toLp _

lemma rawTensor_split (n : ℕ) (f : Fin (n+1) → _root_.Fock.OneParticleSpace) :
    splitUnitary n 0 (rawTensor (n+1) f) =
      Analysis.L2.productFunction volume (Fock.sectorMeasure n) (f 0) (rawTensor n (fun i => f i.succ)) := by
  apply Lp.ext
  filter_upwards [splitUnitary_ae n 0 (rawTensor (n+1) f),
    (splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae (rawTensor_ae (n+1) f),
    Analysis.L2.productFunction_ae volume (Fock.sectorMeasure n) (f 0) (rawTensor n (fun i => f i.succ)),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure _root_.Fock.Momentum)) (ν := Fock.sectorMeasure n)).ae
      (rawTensor_ae n (fun i => f i.succ))] with p h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp only [rawTensorRep,Fin.prod_univ_succ,smul_eq_mul]
  congr 1

lemma rawTensor_zero (f : Fin 0 → _root_.Fock.OneParticleSpace) : rawTensor 0 f = vacuumAdapter (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [rawTensor_ae 0 f,Fock.vacuumEmbedding_ae (1 : ℂ)] with k hk h1
  rw [hk]
  change rawTensorRep 0 f k = Fock.vacuumEmbedding (1 : ℂ) k
  rw [h1]
  simp [rawTensorRep]

def rawPrepend (n : ℕ) (γ : _root_.Fock.OneParticleSpace) : _root_.Fock.AmbientSector n →L[ℂ] _root_.Fock.AmbientSector (n+1) :=
  (splitUnitary n 0).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Analysis.L2.productUnitary volume (Fock.sectorMeasure n)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Analysis.L2.tensorEmbedding volume γ))

lemma rawPrepend_tensor (n : ℕ) (γ : _root_.Fock.OneParticleSpace) (g : Fin n → _root_.Fock.OneParticleSpace) :
    rawPrepend n γ (rawTensor n g) = rawTensor (n+1) (Fin.cons γ g) := by
  apply (splitUnitary n 0).injective
  change splitUnitary n 0 ((splitUnitary n 0).symm
    (Analysis.L2.productUnitary volume (Fock.sectorMeasure n) (Analysis.L2.tensorEmbedding volume γ (rawTensor n g)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,Analysis.L2.productUnitary_tensor,rawTensor_split]
  simp only [Fin.cons_zero,Fin.cons_succ]

lemma rawTensor_dense_criterion (n : ℕ) (V : Submodule ℂ (_root_.Fock.AmbientSector n))
    (hV : IsClosed (V : Set (_root_.Fock.AmbientSector n))) (hT : ∀ f : Fin n → _root_.Fock.OneParticleSpace, rawTensor n f ∈ V) : V = ⊤ := by
  induction n with
  | zero =>
    have h1 : vacuumAdapter (1 : ℂ) ∈ V := by
      rw [← rawTensor_zero (fun i => Fin.elim0 i)]
      exact hT _
    apply top_unique
    intro v _
    obtain ⟨c,rfl⟩ := vacuumAdapter.surjective v
    have h := V.smul_mem c h1
    simpa only [← map_smul,smul_eq_mul,mul_one] using h
  | succ n ih =>
    let U := splitUnitary n 0
    let W : Submodule ℂ (Lp ℂ 2 ((volume : Measure _root_.Fock.Momentum).prod (Fock.sectorMeasure n))) :=
      V.comap U.symm.toLinearMap
    have hW : IsClosed (W : Set (Lp ℂ 2 ((volume : Measure _root_.Fock.Momentum).prod (Fock.sectorMeasure n)))) := hV.preimage U.symm.continuous
    have htop : W = ⊤ := by
      apply MathPhys.L2.rectangle_dense_criterion volume (Fock.sectorMeasure n) W hW
      intro A B hA hB hAf hBf e
      let γ : _root_.Fock.OneParticleSpace := indicatorConstLp 2 hA hAf (1 : ℂ)
      let L := rawPrepend n γ
      let Z : Submodule ℂ (_root_.Fock.AmbientSector n) := V.comap L.toLinearMap
      have hZ : IsClosed (Z : Set (_root_.Fock.AmbientSector n)) := hV.preimage L.continuous
      have hz : Z = ⊤ := by
        apply ih Z hZ
        intro g
        change rawPrepend n γ (rawTensor n g) ∈ V
        rw [rawPrepend_tensor]
        exact hT _
      have hm : L (indicatorConstLp 2 hB hBf e) ∈ V := by
        have hh : indicatorConstLp 2 hB hBf e ∈ Z := hz ▸ Submodule.mem_top
        exact hh
      change U.symm (indicatorConstLp 2 (hA.prod hB) _ e) ∈ V
      change U.symm (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)
        (Analysis.L2.tensorEmbedding volume γ (indicatorConstLp 2 hB hBf e))) ∈ V at hm
      rw [Analysis.L2.productUnitary_tensor,Analysis.L2.productFunction_indicator] at hm
      exact hm
    apply top_unique
    intro v _
    have hm : U v ∈ W := htop ▸ Submodule.mem_top
    change U.symm (U v) ∈ V at hm
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hm

end WeakCoupling.Fock
