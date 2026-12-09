module

public import MathPhys
public import WeakCoupling.Fock.Tensor.GroupAverage
public import MathPhys.Analysis.Operators.DirectSum
public import WeakCoupling.Analysis.L2.Translation
public import WeakCoupling.Fock.Bochner.Coordinates
public import WeakCoupling.Analysis.Forms.Completion
public import WeakCoupling.Analysis.L2.RealMultiplier
public import WeakCoupling.Analysis.HilbertSum.Weighted
public import WeakCoupling.Fock.Tensor.Products

/-!
# Operator-valued creation kernels

An operator-valued smearing function defines continuous creation and annihilation maps between symmetric particle sectors. Their Hilbert-space sums give the maximal operators, with exact square-summability domains. Scalar smearing functions are identified with ordinary bosonic fields.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

section VectorPullback
variable {X Y E G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {μ : Measure X} {ν : Measure Y}

def vectorPullback (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp E 2 ν ≃ₗᵢ[ℂ] Lp E 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he)
    (fun u => ⟨Lp.compMeasurePreserving e.symm (he.symm e) u, by
      change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm (he.symm e) u) = u
      rw [← Lp.compMeasurePreserving_comp_apply]
      have h : (e.symm : Y → X) ∘ e = id := funext e.symm_apply_apply
      simp only [h,Lp.compMeasurePreserving_id_apply]⟩)

lemma vectorPullback_ae (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (u : Lp E 2 ν) :
    vectorPullback e he u =ᵐ[μ] fun x => u (e x) :=
  Lp.coeFn_compMeasurePreserving u he

lemma vectorPullback_amplify (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (F : E →L[ℂ] G) (u : Lp E 2 ν) :
    vectorPullback e he (Analysis.L2.amplify ν F u) = Analysis.L2.amplify μ F (vectorPullback e he u) := by
  apply Lp.ext
  filter_upwards [vectorPullback_ae e he (Analysis.L2.amplify ν F u),
    he.quasiMeasurePreserving.ae (Analysis.L2.amplify_ae ν F u), Analysis.L2.amplify_ae μ F (vectorPullback e he u),
    vectorPullback_ae e he u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄]
  exact h₂

end VectorPullback

section OuterPullback
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

lemma productUnitary_outerPullback (ρ : X ≃ᵐ X) (hρ : MeasurePreserving ρ μ μ)
    (u : Lp (Lp E 2 ν) 2 μ) :
    Analysis.L2.productUnitary μ ν (vectorPullback ρ hρ u) =
      Lp.compMeasurePreserving (Prod.map ρ id) (hρ.prod (MeasurePreserving.id ν))
        (Analysis.L2.productUnitary μ ν u) := by
  let R : Lp E 2 (μ.prod ν) →L[ℂ] Lp E 2 (μ.prod ν) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (Prod.map ρ id) (hρ.prod (MeasurePreserving.id ν))).toContinuousLinearMap
  let U := Analysis.L2.productUnitary (E := E) μ ν
  have h : U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((vectorPullback ρ hρ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) = R := by
    apply MathPhys.L2.product_map_ext μ ν
    intro A B hA hB hAf hBf e
    let hf : (μ.prod ν) (A ×ˢ B) ≠ ∞ := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf
    have hA' := hA.preimage hρ.measurable
    have hAf' : μ (ρ ⁻¹' A) ≠ ∞ := by rwa [hρ.measure_preimage hA.nullMeasurableSet]
    have hi : U.symm (indicatorConstLp 2 (hA.prod hB) hf e) =
        indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e) := by
      apply U.injective
      exact (U.apply_symm_apply _).trans (Analysis.L2.productUnitary_rectangle μ ν A B hA hB hAf hBf e).symm
    change Analysis.L2.productUnitary μ ν (vectorPullback ρ hρ (U.symm (indicatorConstLp 2 (hA.prod hB) hf e))) = _
    rw [hi]
    have houter : vectorPullback ρ hρ (indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e)) =
        indicatorConstLp 2 hA' hAf' (indicatorConstLp 2 hB hBf e) :=
      Lp.indicatorConstLp_compMeasurePreserving hA hAf _ hρ
    rw [houter,Analysis.L2.productUnitary_rectangle]
    symm
    change Lp.compMeasurePreserving (Prod.map ρ id) (hρ.prod (MeasurePreserving.id ν)) _ = _
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    apply MathPhys.L2.indicatorLp_set_congr
    ext p; rfl
  have hv := congrArg (fun L => L (U u)) h
  change U (vectorPullback ρ hρ (U.symm (U u))) = _ at hv
  rw [U.symm_apply_apply] at hv
  exact hv

end OuterPullback

section SectorKernels
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev KernelSector (E : Type*) [NormedAddCommGroup E] (n : ℕ) := Lp E 2 (Fock.sectorMeasure n)
abbrev OperatorValuedBosonKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E →L[ℂ] Lp E 2 (volume : Measure _root_.Fock.Momentum)

def kernelSplit (n : ℕ) : KernelSector E (n+1) ≃ₗᵢ[ℂ]
    Lp (Lp E 2 (volume : Measure _root_.Fock.Momentum)) 2 (Fock.sectorMeasure n) :=
  (vectorPullback (Fock.splitCoordinates n 0).symm (splitCoordinates_inverse_preserving n 0)).trans
    ((Analysis.L2.swapProduct volume (Fock.sectorMeasure n)).trans (Analysis.L2.productUnitary (Fock.sectorMeasure n) volume).symm)

def kernelCreationRaw (F : OperatorValuedBosonKernel E) (n : ℕ) :
    KernelSector E n →L[ℂ] KernelSector E (n+1) :=
  (kernelSplit (E := E) n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Analysis.L2.amplify (Fock.sectorMeasure n) F)

def kernelAnnihilationRaw (F : OperatorValuedBosonKernel E) (n : ℕ) :
    KernelSector E (n+1) →L[ℂ] KernelSector E n :=
  (Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint).comp
    (kernelSplit (E := E) n).toContinuousLinearEquiv.toContinuousLinearMap

lemma kernelCreationRaw_norm (F : OperatorValuedBosonKernel E) (n : ℕ) : ‖kernelCreationRaw F n‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (M := ‖F‖) F.opNorm_nonneg ?_
  intro u
  change ‖(kernelSplit (E := E) n).symm (Analysis.L2.amplify (Fock.sectorMeasure n) F u)‖ ≤ ‖F‖ * ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (Analysis.L2.amplify_norm_le (Fock.sectorMeasure n) F) (norm_nonneg u))

lemma kernelAnnihilationRaw_norm (F : OperatorValuedBosonKernel E) (n : ℕ) : ‖kernelAnnihilationRaw F n‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (M := ‖F‖) F.opNorm_nonneg ?_
  intro u
  let v := kernelSplit (E := E) n u
  change ‖Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint v‖ ≤ ‖F‖ * ‖u‖
  calc
    _ ≤ ‖Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖F.adjoint‖ * ‖v‖ := mul_le_mul_of_nonneg_right (Analysis.L2.amplify_norm_le (Fock.sectorMeasure n) F.adjoint) (norm_nonneg v)
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; exact congrArg (‖F‖ * ·) ((kernelSplit (E := E) n).norm_map u)

lemma kernelRaw_pairing (F : OperatorValuedBosonKernel E) (n : ℕ)
    (u : KernelSector E n) (v : KernelSector E (n+1)) :
    ⟪kernelCreationRaw F n u,v⟫_ℂ = ⟪u,kernelAnnihilationRaw F n v⟫_ℂ := by
  change ⟪(kernelSplit (E := E) n).symm (Analysis.L2.amplify (Fock.sectorMeasure n) F u),v⟫_ℂ =
    ⟪u,Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint (kernelSplit (E := E) n v)⟫_ℂ
  calc
    _ = ⟪Analysis.L2.amplify (Fock.sectorMeasure n) F u,kernelSplit (E := E) n v⟫_ℂ := by
      have h := (kernelSplit (E := E) n).inner_map_map
        ((kernelSplit (E := E) n).symm (Analysis.L2.amplify (Fock.sectorMeasure n) F u)) v
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      exact h.symm
    _ = _ := by
      let T := Analysis.L2.amplify (Fock.sectorMeasure n) F
      let w := kernelSplit (E := E) n v
      calc
        _ = ⟪u,T.adjoint w⟫_ℂ := (T.adjoint_inner_right u w).symm
        _ = _ := congrArg (fun A : Lp (Lp E 2 volume) 2 (Fock.sectorMeasure n) →L[ℂ] KernelSector E n =>
          ⟪u,A w⟫_ℂ) (Analysis.L2.amplify_adjoint (Fock.sectorMeasure n) F)

def kernelPermutation (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    KernelSector E n ≃ₗᵢ[ℂ] KernelSector E n :=
  vectorPullback (Fock.permute n τ) (Fock.permute_preserving n τ)

omit [CompleteSpace E] in
lemma kernelPermutation_ae (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : KernelSector E n) :
    kernelPermutation n τ u =ᵐ[Fock.sectorMeasure n] fun k => u (Fock.permute n τ k) :=
  vectorPullback_ae _ _ _

def extendSpectator (n : ℕ) (τ : Equiv.Perm (Fin n)) : fixesZero n :=
  ⟨(finSuccEquiv n).trans (τ.optionCongr.trans (finSuccEquiv n).symm), by
    change ((finSuccEquiv n).trans (τ.optionCongr.trans (finSuccEquiv n).symm)) 0 = 0
    simp [Equiv.optionCongr]⟩

lemma extendSpectator_succ (n : ℕ) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (extendSpectator n τ : Equiv.Perm (Fin (n+1))) i.succ = (τ i).succ := by
  simp [extendSpectator,Equiv.optionCongr]

lemma kernelSplit_spectator (n : ℕ) (τ : Equiv.Perm (Fin n)) (v : KernelSector E (n+1)) :
    kernelSplit n (kernelPermutation (n+1) (extendSpectator n τ) v) =
      vectorPullback (Fock.permute n τ) (Fock.permute_preserving n τ) (kernelSplit n v) := by
  let μ : Measure _root_.Fock.Momentum := volume
  let ν := Fock.sectorMeasure n
  let e := (Fock.splitCoordinates n 0).symm
  let he := splitCoordinates_inverse_preserving n 0
  let ρ := Fock.permute n τ
  let hρ := Fock.permute_preserving n τ
  let U := Analysis.L2.productUnitary (E := E) ν μ
  let S := Analysis.L2.swapProduct (E := E) μ ν
  let V := vectorPullback (E := E) e he
  apply U.injective
  change U (U.symm (S (V (kernelPermutation (n+1) (extendSpectator n τ) v)))) =
    U (vectorPullback ρ hρ (U.symm (S (V v))))
  rw [U.apply_symm_apply,productUnitary_outerPullback,U.apply_symm_apply]
  have heq (p : _root_.Fock.Configuration n × _root_.Fock.Momentum) :
      Fock.permute (n+1) (extendSpectator n τ) (e p.swap) = e (p.2,ρ p.1) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz := (extendSpectator n τ).property
      change (extendSpectator n τ : Equiv.Perm (Fin (n+1))) 0 = 0 at hz
      simp only [Fock.permute_apply,hz]
      exact (insertCoordinate_same n 0 p.2 p.1).trans (insertCoordinate_same n 0 p.2 (ρ p.1)).symm
    · simp only [Fock.permute_apply,extendSpectator_succ]
      change (Fock.splitCoordinates n 0).symm (p.2,p.1) ((τ j).succ) =
        (Fock.splitCoordinates n 0).symm (p.2,ρ p.1) j.succ
      calc
        _ = p.1 (τ j) := by simpa only [Fin.zero_succAbove] using insertCoordinate_succAbove n 0 p.2 p.1 (τ j)
        _ = ρ p.1 j := (Fock.permute_apply n τ p.1 j).symm
        _ = _ := by simpa only [Fin.zero_succAbove] using (insertCoordinate_succAbove n 0 p.2 (ρ p.1) j).symm
  have hp := hρ.prod (MeasurePreserving.id μ)
  have hs : MeasurePreserving (Prod.swap : _root_.Fock.Configuration n × _root_.Fock.Momentum → _root_.Fock.Momentum × _root_.Fock.Configuration n)
      (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hve (w : KernelSector E (n+1)) : S (V w) =ᵐ[ν.prod μ] fun p => w (e p.swap) :=
    (Analysis.L2.swapProduct_ae μ ν (V w)).trans (hs.quasiMeasurePreserving.ae (vectorPullback_ae e he w))
  apply Lp.ext
  filter_upwards [hve (kernelPermutation (n+1) (extendSpectator n τ) v),
    (he.comp hs).quasiMeasurePreserving.ae (kernelPermutation_ae (n+1) (extendSpectator n τ) v),
    Lp.coeFn_compMeasurePreserving (S (V v)) hp,
    hp.quasiMeasurePreserving.ae (hve v)] with p h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrArg (fun k => v k) (heq p)).trans
    (h₄.symm.trans h₃.symm)))

lemma kernelAnnihilation_spectator (F : OperatorValuedBosonKernel E) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (v : KernelSector E (n+1)) :
    kernelAnnihilationRaw F n (kernelPermutation (n+1) (extendSpectator n τ) v) =
      kernelPermutation n τ (kernelAnnihilationRaw F n v) := by
  change Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint (kernelSplit n (kernelPermutation (n+1) (extendSpectator n τ) v)) =
    vectorPullback (Fock.permute n τ) (Fock.permute_preserving n τ)
      (Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint (kernelSplit n v))
  exact (congrArg (Analysis.L2.amplify (Fock.sectorMeasure n) F.adjoint) (kernelSplit_spectator n τ v)).trans
    (vectorPullback_amplify (Fock.permute n τ) (Fock.permute_preserving n τ)
      F.adjoint (kernelSplit n v)).symm

def kernelPermutationRepresentation (n : ℕ) :
    Equiv.Perm (Fin n) →* (KernelSector E n →L[ℂ] KernelSector E n) where
  toFun τ := (kernelPermutation n τ).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro u
    change kernelPermutation n 1 u = u
    apply Lp.ext
    filter_upwards [kernelPermutation_ae n 1 u] with k hk
    rw [hk]
    exact congrArg (fun z : _root_.Fock.Configuration n => u z) (by
      funext i
      simp [Fock.permute_apply])
  map_mul' τ σ := by
    apply ContinuousLinearMap.ext
    intro u
    change kernelPermutation n (τ * σ) u = kernelPermutation n τ (kernelPermutation n σ u)
    apply Lp.ext
    filter_upwards [kernelPermutation_ae n (τ*σ) u,
      kernelPermutation_ae n τ (kernelPermutation n σ u),
      (Fock.permute_preserving n τ).quasiMeasurePreserving.ae (kernelPermutation_ae n σ u)]
      with k h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    congr 1
    funext i
    simp [Fock.permute_apply,Equiv.Perm.mul_apply]

def kernelFixed (n : ℕ) : ClosedSubmodule ℂ (KernelSector E n) where
  toSubmodule := ⨅ τ : Equiv.Perm (Fin n),
    (kernelPermutationRepresentation (E := E) n τ - 1).ker
  isClosed' := by
    change IsClosed (((⨅ τ : Equiv.Perm (Fin n),
      (kernelPermutationRepresentation (E := E) n τ - 1).ker) :
      Submodule ℂ (KernelSector E n)) : Set (KernelSector E n))
    rw [Submodule.coe_iInf]
    exact isClosed_iInter (fun _ => ContinuousLinearMap.isClosed_ker _)

omit [CompleteSpace E] in
lemma mem_kernelFixed (n : ℕ) (u : KernelSector E n) :
    u ∈ kernelFixed n ↔ ∀ τ : Equiv.Perm (Fin n), kernelPermutation n τ u = u := by
  change u ∈ (⨅ τ : Equiv.Perm (Fin n), (kernelPermutationRepresentation (E := E) n τ - 1).ker) ↔ _
  rw [Submodule.mem_iInf]
  apply forall_congr'
  intro τ
  change kernelPermutation n τ u - u = 0 ↔ _
  exact sub_eq_zero

def kernelSymmetrizer (n : ℕ) : KernelSector E n →L[ℂ] KernelSector E n :=
  groupAverage (kernelPermutationRepresentation n)

omit [CompleteSpace E] in
lemma kernelSymmetrizer_mem (n : ℕ) (u : KernelSector E n) : kernelSymmetrizer n u ∈ kernelFixed n :=
  (mem_kernelFixed n _).mpr (fun τ =>
    congrArg (fun A : KernelSector E n →L[ℂ] KernelSector E n => A u)
      (element_mul_groupAverage (kernelPermutationRepresentation n) τ))

lemma kernelAnnihilationRaw_mem (F : OperatorValuedBosonKernel E) (n : ℕ) (v : KernelSector E (n+1))
    (hv : v ∈ kernelFixed (n+1)) : kernelAnnihilationRaw F n v ∈ kernelFixed n := by
  apply (mem_kernelFixed n _).mpr
  intro τ
  rw [← kernelAnnihilation_spectator,(mem_kernelFixed _ _).mp hv (extendSpectator n τ)]

omit [CompleteSpace E] in
lemma kernelSymmetrizer_of_fixed (n : ℕ) (u : KernelSector E n) (hu : u ∈ kernelFixed n) :
    kernelSymmetrizer n u = u := by
  let G := Equiv.Perm (Fin n)
  have he (τ : G) : kernelPermutationRepresentation n τ u = u := (mem_kernelFixed n u).mp hu τ
  change groupAverage (kernelPermutationRepresentation n) u = u
  rw [groupAverage_apply]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hn,one_smul]

omit [CompleteSpace E] in
lemma kernelPermutation_pairing (n : ℕ) (τ : Equiv.Perm (Fin n)) (u v : KernelSector E n) :
    ⟪kernelPermutation n τ u,v⟫_ℂ = ⟪u,kernelPermutation n τ⁻¹ v⟫_ℂ := by
  let R := kernelPermutationRepresentation (E := E) n
  have he : kernelPermutation n τ (kernelPermutation n τ⁻¹ v) = v := by
    change (R τ * R τ⁻¹) v = v
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have h := (kernelPermutation (E := E) n τ).inner_map_map u (kernelPermutation n τ⁻¹ v)
  rw [he] at h
  exact h

omit [CompleteSpace E] in
lemma kernelSymmetrizer_pairing (n : ℕ) (u v : KernelSector E n) :
    ⟪kernelSymmetrizer n u,v⟫_ℂ = ⟪u,kernelSymmetrizer n v⟫_ℂ := by
  change ⟪groupAverage (kernelPermutationRepresentation n) u,v⟫_ℂ =
    ⟪u,groupAverage (kernelPermutationRepresentation n) v⟫_ℂ
  rw [groupAverage_apply,groupAverage_apply,inner_smul_left,inner_smul_right,sum_inner,inner_sum]
  simp only [map_inv₀,map_natCast]
  congr 1
  change (∑ τ : Equiv.Perm (Fin n), ⟪kernelPermutation n τ u,v⟫_ℂ) =
    ∑ τ : Equiv.Perm (Fin n), ⟪u,kernelPermutation n τ v⟫_ℂ
  simp_rw [kernelPermutation_pairing]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)

omit [CompleteSpace E] in
lemma kernelSymmetrizer_norm_le (n : ℕ) (u : KernelSector E n) :
    ‖kernelSymmetrizer n u‖ ≤ ‖u‖ := by
  let w := kernelSymmetrizer n u
  have h : ⟪w,w⟫_ℂ = ⟪u,w⟫_ℂ :=
    (kernelSymmetrizer_pairing n u w).trans
      (congrArg (fun z => ⟪u,z⟫_ℂ) (kernelSymmetrizer_of_fixed n w (kernelSymmetrizer_mem n u)))
  have hb : ‖w‖^2 ≤ ‖u‖ * ‖w‖ := by
    calc
      _ = (⟪w,w⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) w
      _ = (⟪u,w⟫_ℂ).re := congrArg Complex.re h
      _ ≤ ‖⟪u,w⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  exact (show ‖w‖ ≤ ‖u‖ by nlinarith [norm_nonneg w,norm_nonneg u])

def kernelFixedInclusion (n : ℕ) :
    kernelFixed (E := E) n →ₗᵢ[ℂ] KernelSector E n :=
  (kernelFixed n).toSubmodule.subtypeₗᵢ

def kernelFixedProjection (n : ℕ) : KernelSector E n →L[ℂ] kernelFixed (E := E) n :=
  (kernelSymmetrizer n).codRestrict (kernelFixed n).toSubmodule (kernelSymmetrizer_mem n)

def kernelCreation (F : OperatorValuedBosonKernel E) (n : ℕ) :
    kernelFixed (E := E) n →L[ℂ] kernelFixed (E := E) (n+1) :=
  (Real.sqrt (n+1 : ℕ) : ℂ) •
    ((kernelFixedProjection (n+1)).comp ((kernelCreationRaw F n).comp (kernelFixedInclusion n).toContinuousLinearMap))

def kernelAnnihilation (F : OperatorValuedBosonKernel E) (n : ℕ) :
    kernelFixed (E := E) (n+1) →L[ℂ] kernelFixed (E := E) n :=
  (Real.sqrt (n+1 : ℕ) : ℂ) •
    (((kernelAnnihilationRaw F n).comp (kernelFixedInclusion (n+1)).toContinuousLinearMap).codRestrict
      (kernelFixed n).toSubmodule (fun v => kernelAnnihilationRaw_mem F n v v.property))

lemma kernelCreation_value (F : OperatorValuedBosonKernel E) (n : ℕ) (u : kernelFixed (E := E) n) :
    (kernelCreation F n u : KernelSector E (n+1)) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • kernelSymmetrizer (n+1) (kernelCreationRaw F n u) := rfl

lemma kernelAnnihilation_value (F : OperatorValuedBosonKernel E) (n : ℕ) (v : kernelFixed (E := E) (n+1)) :
    (kernelAnnihilation F n v : KernelSector E n) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • kernelAnnihilationRaw F n v := rfl

lemma kernelCreation_norm (F : OperatorValuedBosonKernel E) (n : ℕ) :
    ‖kernelCreation F n‖ ≤ Real.sqrt (n+1 : ℕ) * ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) F.opNorm_nonneg) ?_
  intro u
  change ‖(kernelCreation F n u : KernelSector E (n+1))‖ ≤ _ * ‖(u : KernelSector E n)‖
  rw [kernelCreation_value,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((kernelSymmetrizer_norm_le _ _).trans ?_) (Real.sqrt_nonneg _)
  exact ((kernelCreationRaw F n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (kernelCreationRaw_norm F n) (norm_nonneg (u : KernelSector E n)))

lemma kernelAnnihilation_norm (F : OperatorValuedBosonKernel E) (n : ℕ) :
    ‖kernelAnnihilation F n‖ ≤ Real.sqrt (n+1 : ℕ) * ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) F.opNorm_nonneg) ?_
  intro v
  change ‖(kernelAnnihilation F n v : KernelSector E n)‖ ≤ _ * ‖(v : KernelSector E (n+1))‖
  rw [kernelAnnihilation_value,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact ((kernelAnnihilationRaw F n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (kernelAnnihilationRaw_norm F n) (norm_nonneg (v : KernelSector E (n+1))))

lemma kernelCreation_pairing (F : OperatorValuedBosonKernel E) (n : ℕ)
    (u : kernelFixed (E := E) n) (v : kernelFixed (E := E) (n+1)) :
    ⟪kernelCreation F n u,v⟫_ℂ = ⟪u,kernelAnnihilation F n v⟫_ℂ := by
  change ⟪(kernelCreation F n u : KernelSector E (n+1)),(v : KernelSector E (n+1))⟫_ℂ =
    ⟪(u : KernelSector E n),(kernelAnnihilation F n v : KernelSector E n)⟫_ℂ
  rw [kernelCreation_value,kernelAnnihilation_value,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,kernelSymmetrizer_pairing,kernelSymmetrizer_of_fixed _ _ v.property,kernelRaw_pairing]

end SectorKernels

section KernelIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def isometryIntoSubmodule {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (T : H →ₗᵢ[ℂ] G) (V : Submodule ℂ G)
    (h : ∀ u, T u ∈ V) : H →ₗᵢ[ℂ] V where
  toLinearMap := T.toLinearMap.codRestrict V h
  norm_map' := T.norm_map

def kernelVacuumIsometry : E →ₗᵢ[ℂ] KernelSector E 0 where
  toFun c := Lp.const 2 (Fock.sectorMeasure 0) c
  map_add' c d := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (Fock.sectorMeasure 0) (c+d),
      Lp.coeFn_const 2 (Fock.sectorMeasure 0) c,Lp.coeFn_const 2 (Fock.sectorMeasure 0) d,
      Lp.coeFn_add (Lp.const 2 (Fock.sectorMeasure 0) c) (Lp.const 2 (Fock.sectorMeasure 0) d)]
      with k h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg₂ (· + ·) h₂ h₃).symm.trans h₄.symm)
  map_smul' c d := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (Fock.sectorMeasure 0) (c • d),
      Lp.coeFn_const 2 (Fock.sectorMeasure 0) d,Lp.coeFn_smul c (Lp.const 2 (Fock.sectorMeasure 0) d)]
      with k h₁ h₂ h₃
    exact h₁.trans ((congrArg (c • ·) h₂).symm.trans h₃.symm)
  norm_map' c := by
    change ‖Lp.const 2 (Fock.sectorMeasure 0) c‖ = ‖c‖
    have h := Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := Fock.sectorMeasure 0) (c := c)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [measureReal_def] using h

omit [CompleteSpace E] in
lemma kernelVacuum_ae (c : E) : kernelVacuumIsometry c =ᵐ[Fock.sectorMeasure 0] fun _ => c :=
  Lp.coeFn_const _ _ _

def kernelVacuum : E ≃ₗᵢ[ℂ] KernelSector E 0 :=
  LinearIsometryEquiv.ofSurjective kernelVacuumIsometry (fun u => ⟨u (fun i => Fin.elim0 i), by
    apply Lp.ext
    exact (kernelVacuum_ae _).trans
      (Filter.Eventually.of_forall (fun k => congrArg u (Subsingleton.elim _ k)))⟩)

omit [CompleteSpace E] in
lemma kernelVacuum_fixed (u : KernelSector E 0) : u ∈ kernelFixed 0 := by
  apply (mem_kernelFixed 0 _).mpr
  intro τ
  apply Lp.ext
  exact (kernelPermutation_ae 0 τ u).trans
    (Filter.Eventually.of_forall (fun k => congrArg u (Subsingleton.elim _ _)))

def kernelFixedVacuumIsometry : E →ₗᵢ[ℂ] kernelFixed (E := E) 0 :=
  isometryIntoSubmodule (kernelVacuumIsometry (E := E)) (kernelFixed 0).toSubmodule
    (fun u => kernelVacuum_fixed (kernelVacuumIsometry u))

omit [CompleteSpace E] in
lemma kernelFixedVacuum_surjective : Function.Surjective (kernelFixedVacuumIsometry (E := E)) := by
  intro v
  refine ⟨(kernelVacuum (E := E)).symm (v : KernelSector E 0), Subtype.ext ?_⟩
  change kernelVacuum ((kernelVacuum (E := E)).symm (v : KernelSector E 0)) = _
  exact (kernelVacuum (E := E)).apply_symm_apply _

def kernelFixedVacuum : E ≃ₗᵢ[ℂ] kernelFixed (E := E) 0 :=
  LinearIsometryEquiv.ofSurjective kernelFixedVacuumIsometry kernelFixedVacuum_surjective

lemma scalarSmearingKernelPermutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (v : _root_.Fock.AmbientSector n) :
    kernelPermutation n τ v = Fock.permutation n τ v := rfl

lemma scalarSmearingKernelFixed_iff (n : ℕ) (v : _root_.Fock.AmbientSector n) :
    v ∈ kernelFixed (E := ℂ) n ↔ v ∈ Fock.symmetricSector n := by
  rw [mem_kernelFixed]
  change (∀ τ, kernelPermutation n τ v = v) ↔ ∀ τ, Fock.permutation n τ v = v
  simp only [scalarSmearingKernelPermutation]

def ordinarySectorKernel (n : ℕ) : _root_.Fock.Sector n ≃ₗᵢ[ℂ] kernelFixed (E := ℂ) n :=
  match n with
  | 0 => kernelFixedVacuum
  | n+1 => LinearIsometryEquiv.ofSurjective
      (isometryIntoSubmodule (sectorInclusion n) (kernelFixed (n+1)).toSubmodule
        (fun u => (scalarSmearingKernelFixed_iff _ _).mpr u.property))
      (fun v => ⟨⟨v,(scalarSmearingKernelFixed_iff _ _).mp v.property⟩,Subtype.ext rfl⟩)

end KernelIdentification

section MaximalSectorMap
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]

def sectorOutputGraph (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) : Submodule ℂ (lp E 2 × lp E 2) where
  carrier := {p | ∀ n, p.2 n = W p.1 n}
  zero_mem' := by intro n; change (0 : lp E 2) n = W 0 n; rw [map_zero]; rfl
  add_mem' := by
    intro p q hp hq n
    change p.2 n + q.2 n = W (p.1 + q.1) n
    rw [map_add]
    exact congrArg₂ (· + ·) (hp n) (hq n)
  smul_mem' := by
    intro c p hp n
    change c • p.2 n = W (c • p.1) n
    rw [map_smul]
    exact congrArg (c • ·) (hp n)

lemma sectorOutputGraph_single_valued (W : lp E 2 →ₗ[ℂ] (∀ n, E n))
    (p : lp E 2 × lp E 2) (hp : p ∈ sectorOutputGraph W) (h0 : p.1 = 0) : p.2 = 0 := by
  apply lp.ext
  funext n
  have h : p.2 n = W p.1 n := hp n
  rw [h0,map_zero] at h
  exact h

def sectorOutputMap (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) : lp E 2 →ₗ.[ℂ] lp E 2 :=
  (sectorOutputGraph W).toLinearPMap

lemma sectorOutputMap_graph (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) :
    (sectorOutputMap W).graph = sectorOutputGraph W :=
  Submodule.toLinearPMap_graph_eq _ (sectorOutputGraph_single_valued W)

def creationSectorOutput (C : ∀ n, E n →L[ℂ] E (n+1)) : lp E 2 →ₗ[ℂ] (∀ n, E n) where
  toFun u := fun n => match n with | 0 => 0 | n+1 => C n (u n)
  map_add' u v := by
    funext n
    cases n with
    | zero => exact (zero_add (0 : E 0)).symm | succ n => exact map_add (C n) (u n) (v n)
  map_smul' c u := by
    funext n
    cases n with
    | zero => exact (smul_zero c).symm | succ n => exact map_smul (C n) c (u n)

end MaximalSectorMap
section SectorTransport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
  (R : ∀ n, G n ≃ₗᵢ[ℂ] kernelFixed (E := E) n)

def sectorCreation (F : OperatorValuedBosonKernel E) (n : ℕ) : G n →L[ℂ] G (n+1) :=
  (R (n+1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kernelCreation F n).comp (R n).toContinuousLinearEquiv.toContinuousLinearMap)

def sectorAnnihilation (F : OperatorValuedBosonKernel E) (n : ℕ) : G (n+1) →L[ℂ] G n :=
  (R n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kernelAnnihilation F n).comp (R (n+1)).toContinuousLinearEquiv.toContinuousLinearMap)

lemma sectorCreation_norm (F : OperatorValuedBosonKernel E) (n : ℕ) :
    ‖sectorCreation R F n‖ ≤ Real.sqrt (n+1 : ℕ) * ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) F.opNorm_nonneg) ?_
  intro u
  change ‖(R (n+1)).symm (kernelCreation F n (R n u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,← (R n).norm_map u]
  exact ((kernelCreation F n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (kernelCreation_norm F n) (norm_nonneg (R n u)))

lemma sectorAnnihilation_norm (F : OperatorValuedBosonKernel E) (n : ℕ) :
    ‖sectorAnnihilation R F n‖ ≤ Real.sqrt (n+1 : ℕ) * ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) F.opNorm_nonneg) ?_
  intro u
  change ‖(R n).symm (kernelAnnihilation F n (R (n+1) u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,← (R (n+1)).norm_map u]
  exact ((kernelAnnihilation F n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (kernelAnnihilation_norm F n) (norm_nonneg (R (n+1) u)))

lemma sectorCreation_pairing (F : OperatorValuedBosonKernel E) (n : ℕ) (u : G n) (v : G (n+1)) :
    ⟪sectorCreation R F n u,v⟫_ℂ = ⟪u,sectorAnnihilation R F n v⟫_ℂ := by
  have hc := (R (n+1)).inner_map_map (sectorCreation R F n u) v
  have ha := (R n).inner_map_map u (sectorAnnihilation R F n v)
  change ⟪R (n+1) ((R (n+1)).symm (kernelCreation F n (R n u))),R (n+1) v⟫_ℂ = _ at hc
  change ⟪R n u,R n ((R n).symm (kernelAnnihilation F n (R (n+1) v)))⟫_ℂ = _ at ha
  rw [LinearIsometryEquiv.apply_symm_apply] at hc ha
  exact hc.symm.trans ((kernelCreation_pairing F n (R n u) (R (n+1) v)).trans ha)

end SectorTransport

def scalarSmearingKernel (f : _root_.Fock.OneParticleSpace) : OperatorValuedBosonKernel ℂ := ContinuousLinearMap.toSpanSingleton ℂ f

def smearedCreation (f : _root_.Fock.OneParticleSpace) : _root_.Fock.Space →ₗ.[ℂ] _root_.Fock.Space :=
  _root_.lp.raise (sectorCreation ordinarySectorKernel (scalarSmearingKernel f))

def smearedAnnihilation (f : _root_.Fock.OneParticleSpace) : _root_.Fock.Space →ₗ.[ℂ] _root_.Fock.Space :=
  _root_.lp.lower (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f))

section VacuumAction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma kernelVacuum_amplify {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (F : E →L[ℂ] G) (u : E) :
    Analysis.L2.amplify (Fock.sectorMeasure 0) F (kernelVacuum u) = kernelVacuum (F u) := by
  apply Lp.ext
  filter_upwards [Analysis.L2.amplify_ae (Fock.sectorMeasure 0) F (kernelVacuum u), kernelVacuum_ae u,
    kernelVacuum_ae (F u)] with k h₁ h₂ h₃
  exact h₁.trans ((congrArg F h₂).trans h₃.symm)

lemma kernelVacuum_product (v : Lp E 2 (volume : Measure _root_.Fock.Momentum)) :
    Analysis.L2.productUnitary (Fock.sectorMeasure 0) volume (kernelVacuum v) =
      Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ := Fock.sectorMeasure 0) (ν := volume)) v := by
  let μ : Measure _root_.Fock.Momentum := volume
  let ν := Fock.sectorMeasure 0
  let f : Lp ℂ 2 ν := kernelVacuum (1 : ℂ)
  have hf : Analysis.L2.tensorEmbedding ν f v = kernelVacuum v := by
    apply Lp.ext
    change Analysis.L2.amplify ν (ContinuousLinearMap.toSpanSingleton ℂ v) f =ᵐ[ν] _
    filter_upwards [Analysis.L2.amplify_ae ν (ContinuousLinearMap.toSpanSingleton ℂ v) f,
      kernelVacuum_ae (1 : ℂ),kernelVacuum_ae v] with k h₁ h₂ h₃
    rw [h₁]
    change f k • v = kernelVacuum v k
    rw [show f k = 1 from h₂,one_smul]
    exact h₃.symm
  rw [← hf,Analysis.L2.productUnitary_tensor]
  apply Lp.ext
  filter_upwards [Analysis.L2.productFunction_ae ν μ f v,
    Lp.coeFn_compMeasurePreserving v (measurePreserving_snd (μ := ν) (ν := μ)),
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae (kernelVacuum_ae (1 : ℂ))]
    with p h₁ h₂ h₃
  rw [h₁]
  change f p.1 • v p.2 = _
  rw [show f p.1 = 1 from h₃,one_smul]
  exact h₂.symm

lemma kernelCreationRaw_vacuum (F : OperatorValuedBosonKernel E) (u : E) :
    kernelCreationRaw F 0 (kernelVacuum u) = (kernelSplit (E := E) 0).symm (kernelVacuum (F u)) :=
  congrArg (kernelSplit (E := E) 0).symm (kernelVacuum_amplify F u)

lemma kernelAnnihilationRaw_vacuum (F : OperatorValuedBosonKernel E) (v : Lp E 2 (volume : Measure _root_.Fock.Momentum)) :
    kernelAnnihilationRaw F 0 ((kernelSplit (E := E) 0).symm (kernelVacuum v)) =
      kernelVacuum (F.adjoint v) := by
  change Analysis.L2.amplify (Fock.sectorMeasure 0) F.adjoint
    ((kernelSplit (E := E) 0) ((kernelSplit (E := E) 0).symm (kernelVacuum v))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact kernelVacuum_amplify F.adjoint v

lemma oneBosonCoordinate_preserving :
    MeasurePreserving (fun k : _root_.Fock.Configuration 1 => k 0) (Fock.sectorMeasure 1) (volume : Measure _root_.Fock.Momentum) :=
  (measurePreserving_fst (μ := (volume : Measure _root_.Fock.Momentum)) (ν := Fock.sectorMeasure 0)).comp
    (Fock.splitCoordinates_preserving 0 0)

lemma kernelSplit_vacuum_one (v : Lp E 2 (volume : Measure _root_.Fock.Momentum)) :
    (kernelSplit (E := E) 0).symm (kernelVacuum v) =
      Lp.compMeasurePreserving (fun k : _root_.Fock.Configuration 1 => k 0) oneBosonCoordinate_preserving v := by
  let μ : Measure _root_.Fock.Momentum := volume
  let ν := Fock.sectorMeasure 0
  let U := Analysis.L2.productUnitary (E := E) ν μ
  let S := Analysis.L2.swapProduct (E := E) μ ν
  let e := (Fock.splitCoordinates 0 0).symm
  let he := splitCoordinates_inverse_preserving 0 0
  let T := kernelSplit (E := E) 0
  let w := Lp.compMeasurePreserving (fun k : _root_.Fock.Configuration 1 => k 0) oneBosonCoordinate_preserving v
  apply T.injective
  rw [T.apply_symm_apply]
  apply U.injective
  change U (kernelVacuum v) = U (U.symm (S (vectorPullback e he w)))
  rw [kernelVacuum_product,U.apply_symm_apply]
  have hs : MeasurePreserving (Prod.swap : _root_.Fock.Configuration 0 × _root_.Fock.Momentum → _root_.Fock.Momentum × _root_.Fock.Configuration 0)
      (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (measurePreserving_snd (μ := ν) (ν := μ)),
    Analysis.L2.swapProduct_ae μ ν (vectorPullback e he w),
    hs.quasiMeasurePreserving.ae (vectorPullback_ae e he w),
    (he.comp hs).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v oneBosonCoordinate_preserving)]
    with p h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg (fun k => v k) (insertCoordinate_same 0 0 p.2 p.1).symm).trans
    (h₄.symm.trans (h₃.symm.trans h₂.symm)))

omit [CompleteSpace E] in
lemma kernelFixed_one (v : KernelSector E 1) : v ∈ kernelFixed 1 := by
  apply (mem_kernelFixed 1 _).mpr
  intro τ
  apply Lp.ext
  filter_upwards [kernelPermutation_ae 1 τ v] with k hk
  exact hk.trans (congrArg (fun z : _root_.Fock.Configuration 1 => v z) (by
    funext i
    rw [Fock.permute_apply]
    exact congrArg k (Subsingleton.elim _ _)))

def kernelOneBosonAmbient : Lp E 2 (volume : Measure _root_.Fock.Momentum) ≃ₗᵢ[ℂ] KernelSector E 1 :=
  (kernelVacuum (E := Lp E 2 volume)).trans (kernelSplit (E := E) 0).symm

def kernelOneBosonIsometry : Lp E 2 (volume : Measure _root_.Fock.Momentum) →ₗᵢ[ℂ] kernelFixed (E := E) 1 :=
  isometryIntoSubmodule (kernelOneBosonAmbient (E := E)).toLinearIsometry (kernelFixed 1).toSubmodule
    (fun _v => kernelFixed_one _)

lemma kernelOneBoson_surjective : Function.Surjective (kernelOneBosonIsometry (E := E)) := by
  intro v
  let T := kernelOneBosonAmbient (E := E)
  refine ⟨T.symm (v : KernelSector E 1),Subtype.ext ?_⟩
  change T (T.symm (v : KernelSector E 1)) = _
  exact T.apply_symm_apply _

def kernelOneBoson : Lp E 2 (volume : Measure _root_.Fock.Momentum) ≃ₗᵢ[ℂ] kernelFixed (E := E) 1 :=
  LinearIsometryEquiv.ofSurjective kernelOneBosonIsometry kernelOneBoson_surjective

lemma kernelOneBoson_coe (v : Lp E 2 (volume : Measure _root_.Fock.Momentum)) :
    (kernelOneBoson v : KernelSector E 1) = (kernelSplit (E := E) 0).symm (kernelVacuum v) := rfl

omit [CompleteSpace E] in
lemma kernelFixedVacuum_coe (u : E) : (kernelFixedVacuum u : KernelSector E 0) = kernelVacuum u := rfl

lemma kernelCreation_vacuum (F : OperatorValuedBosonKernel E) (u : E) :
    kernelCreation F 0 (kernelFixedVacuum u) = kernelOneBoson (F u) := by
  apply Subtype.ext
  rw [kernelCreation_value,kernelSymmetrizer_of_fixed _ _ (kernelFixed_one _),kernelFixedVacuum_coe,kernelOneBoson_coe]
  simpa using kernelCreationRaw_vacuum F u

lemma kernelAnnihilation_vacuum (F : OperatorValuedBosonKernel E) (v : Lp E 2 (volume : Measure _root_.Fock.Momentum)) :
    kernelAnnihilation F 0 (kernelOneBoson v) = kernelFixedVacuum (F.adjoint v) := by
  apply Subtype.ext
  rw [kernelAnnihilation_value,kernelOneBoson_coe,kernelFixedVacuum_coe]
  simpa using kernelAnnihilationRaw_vacuum F v

end VacuumAction

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in
lemma scalarSmearingKernelCreationRaw (f : _root_.Fock.OneParticleSpace) (n : ℕ) (u : _root_.Fock.AmbientSector n) :
    kernelCreationRaw (scalarSmearingKernel f) n u = prependProduct n f u := by
  let μ : Measure _root_.Fock.Momentum := volume
  let ν := Fock.sectorMeasure n
  let S := Analysis.L2.swapProduct (E := ℂ) μ ν
  let U := Analysis.L2.productUnitary (E := ℂ) ν μ
  let V := splitUnitary n 0
  apply V.injective
  apply S.injective
  have he : S (V (kernelCreationRaw (scalarSmearingKernel f) n u)) =
      U (Analysis.L2.tensorEmbedding ν u f) := by
    have h : U.symm (S (V (kernelCreationRaw (scalarSmearingKernel f) n u))) = Analysis.L2.tensorEmbedding ν u f :=
      (kernelSplit (E := ℂ) n).apply_symm_apply (Analysis.L2.tensorEmbedding ν u f)
    exact ((U.apply_symm_apply _).symm.trans (congrArg U h))
  have hp : V (prependProduct n f u) = Analysis.L2.productFunction μ ν f u := V.apply_symm_apply _
  rw [he,hp,Analysis.L2.productUnitary_tensor]
  apply Lp.ext
  have hs : MeasurePreserving (Prod.swap : _root_.Fock.Configuration n × _root_.Fock.Momentum → _root_.Fock.Momentum × _root_.Fock.Configuration n)
      (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  filter_upwards [Analysis.L2.productFunction_ae ν μ u f,Analysis.L2.swapProduct_ae μ ν (Analysis.L2.productFunction μ ν f u),
    hs.quasiMeasurePreserving.ae (Analysis.L2.productFunction_ae μ ν f u)] with p h₁ h₂ h₃
  exact h₁.trans ((mul_comm _ _).trans (h₃.symm.trans h₂.symm))

lemma scalarSmearingKernelSymmetrizer (n : ℕ) (u : _root_.Fock.AmbientSector n) :
    kernelSymmetrizer n u = Fock.symmetrizer n u := by
  change groupAverage (kernelPermutationRepresentation n) u = Fock.symmetrizer n u
  rw [groupAverage_apply,Fock.symmetrizer_apply,Fintype.card_perm,Fintype.card_fin]
  rfl

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in
lemma smearedCreationSector_ae (f : _root_.Fock.OneParticleSpace) (n : ℕ) (u : _root_.Fock.Sector n) :
    ((sectorInclusion n (sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n u) :
      _root_.Fock.AmbientSector (n+1)) : _root_.Fock.Configuration (n+1) → ℂ) =ᵐ[Fock.sectorMeasure (n+1)] fun k =>
      (((Real.sqrt (n+1 : ℕ) : ℝ) : ℂ)⁻¹) *
        ∑ j : Fin (n+1), f (k j) * (↑(ordinarySectorKernel n u) : _root_.Fock.AmbientSector n)
          (fun i => k (j.succAbove i)) := by
  let v : _root_.Fock.AmbientSector n := (ordinarySectorKernel n u : kernelFixed (E := ℂ) n)
  have hv : v ∈ Fock.symmetricSector n := (scalarSmearingKernelFixed_iff n v).mp (ordinarySectorKernel n u).property
  have he : (sectorInclusion n (sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n u)) =
      (kernelCreation (scalarSmearingKernel f) n (ordinarySectorKernel n u) : _root_.Fock.AmbientSector (n+1)) := by
    have h := (ordinarySectorKernel (n+1)).apply_symm_apply
      (kernelCreation (scalarSmearingKernel f) n (ordinarySectorKernel n u))
    exact congrArg (fun w : kernelFixed (E := ℂ) (n+1) => (w : _root_.Fock.AmbientSector (n+1))) h
  rw [he,kernelCreation_value,scalarSmearingKernelSymmetrizer,scalarSmearingKernelCreationRaw]
  exact creationAverage_ae n f v hv

lemma smearedCreation_zero (f : _root_.Fock.OneParticleSpace) (u : (smearedCreation f).domain) :
    smearedCreation f u 0 = 0 := _root_.lp.raise_zero _ u

lemma smearedCreation_succ (f : _root_.Fock.OneParticleSpace) (u : (smearedCreation f).domain) (n : ℕ) :
    smearedCreation f u (n+1) = sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n ((u : _root_.Fock.Space) n) :=
  _root_.lp.raise_succ _ u n

lemma smearedAnnihilation_apply (f : _root_.Fock.OneParticleSpace) (u : (smearedAnnihilation f).domain) (n : ℕ) :
    smearedAnnihilation f u n = sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n ((u : _root_.Fock.Space) (n+1)) :=
  _root_.lp.lower_apply _ u n

end WeakCoupling.Fock
