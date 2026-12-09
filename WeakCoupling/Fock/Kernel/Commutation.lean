module

public import MathPhys
public import WeakCoupling.Fock.Kernel.TwoFields
public import WeakCoupling.Fock.Tensor.GroupAverage
public import WeakCoupling.Fock.Kernel.CreationSymmetry

/-!
# Canonical commutation relations on number domains

Creation and annihilation satisfy the canonical commutation relations on
the number-operator domain. Sector calculations also give the exact difference
of their squared norms on the maximal common domain.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

lemma ccr_kernel_vacuum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F G : OperatorValuedBosonKernel E) (u : E) :
    kernelAnnihilation F 0 (kernelCreation G 0 (kernelFixedVacuum u)) =
      kernelFixedVacuum (F.adjoint (G u)) := by
  rw [kernelCreation_vacuum,kernelAnnihilation_vacuum]

lemma ccr_ordinary_kernel_adjoint (f : _root_.Fock.OneParticleSpace) : (scalarSmearingKernel f).adjoint = innerSL ℂ f :=
  ContinuousLinearMap.adjoint_toSpanSingleton f

lemma ccr_ordinary_vacuum (f g : _root_.Fock.OneParticleSpace) (u : ℂ) :
    sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) 0
      (sectorCreation ordinarySectorKernel (scalarSmearingKernel g) 0 u) = ⟪f,g⟫_ℂ • u := by
  change (ordinarySectorKernel 0).symm
    (kernelAnnihilation (scalarSmearingKernel f) 0 ((ordinarySectorKernel 1)
      ((ordinarySectorKernel 1).symm (kernelCreation (scalarSmearingKernel g) 0 (ordinarySectorKernel 0 u))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change WeakCoupling.Fock.kernelFixedVacuum.symm
    (kernelAnnihilation (scalarSmearingKernel f) 0 (kernelCreation (scalarSmearingKernel g) 0 (kernelFixedVacuum u))) = _
  rw [ccr_kernel_vacuum,LinearIsometryEquiv.symm_apply_apply,ccr_ordinary_kernel_adjoint]
  change ⟪f,u • g⟫_ℂ = ⟪f,g⟫_ℂ * u
  rw [inner_smul_right,mul_comm]

lemma ccr_closed_norm_completion
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : H →ₗ.[ℂ] H) (hC : C.IsClosed) (x y z : ℕ → H) (u a : H)
    (hx : Tendsto x atTop (𝓝 u)) (hz : Tendsto z atTop (𝓝 a))
    (hgraph : ∀ n, (x n,y n) ∈ C.graph) (c : ℝ) (hc : 0 ≤ c)
    (hdiff : ∀ n m, ‖y n-y m‖^2 = ‖z n-z m‖^2+c^2*‖x n-x m‖^2)
    (hnorm : ∀ n, ‖y n‖^2 = ‖z n‖^2+c^2*‖x n‖^2) :
    ∃ b, Tendsto y atTop (𝓝 b) ∧ (u,b) ∈ C.graph ∧ ‖b‖^2 = ‖a‖^2+c^2*‖u‖^2 := by
  have hbound (n m : ℕ) : ‖y n-y m‖ ≤ ‖z n-z m‖+c*‖x n-x m‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))).mp
    rw [hdiff]
    nlinarith [mul_nonneg (norm_nonneg (z n-z m)) (mul_nonneg hc (norm_nonneg (x n-x m)))]
  have hyc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hc1 : 0 < c+1 := by linarith
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε/(2*(c+1))) (by positivity)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε/2) (by positivity)
    refine ⟨max N M,fun n hn m hm => ?_⟩
    have h₁ : ‖x n-x m‖ < ε/(2*(c+1)) := by
      simpa only [dist_eq_norm] using hN n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have h₂ : ‖z n-z m‖ < ε/2 := by
      simpa only [dist_eq_norm] using hM n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm]
    have h₃ := mul_lt_mul_of_pos_left h₁ hc1
    have h₄ : (c+1)*(ε/(2*(c+1))) = ε/2 := by
      field_simp
    rw [h₄] at h₃
    have h₅ : c*‖x n-x m‖ ≤ (c+1)*‖x n-x m‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith [hbound n m]
  obtain ⟨b,hy⟩ := cauchySeq_tendsto_of_complete hyc
  have hg : (u,b) ∈ C.graph := hC.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall hgraph)
  have hlim : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 (‖a‖^2+c^2*‖u‖^2)) :=
    ((hz.norm.pow 2).add ((hx.norm.pow 2).const_mul (c^2))).congr'
      (Eventually.of_forall (fun n => (hnorm n).symm))
  exact ⟨b,hy,hg,tendsto_nhds_unique (hy.norm.pow 2) hlim⟩

lemma ccr_contraction_tensor
    {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f g : Lp ℂ 2 μ) (u : H) :
    Analysis.L2.contraction μ f (Analysis.L2.tensorEmbedding μ g u) = ⟪f,g⟫_ℂ • u := by
  change (∫ x, (starRingEnd ℂ) (f x) • Analysis.L2.tensorEmbedding μ g u x ∂μ) = _
  rw [L2.inner_def]
  calc
    _ = ∫ x, ⟪f x,g x⟫_ℂ • u ∂μ := by
      apply integral_congr_ae
      filter_upwards [Analysis.L2.tensorEmbedding_ae μ g u] with x hx
      rw [hx]
      simp only [smul_smul,RCLike.inner_apply,mul_comm]
    _ = _ := integral_smul_const _ _

lemma ccr_prepend_inner (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u v : _root_.Fock.AmbientSector n) :
    ⟪prependProduct n f u,prependProduct n g v⟫_ℂ = ⟪f,g⟫_ℂ*⟪u,v⟫_ℂ := by
  calc
    _ = ⟪Analysis.L2.productFunction volume (Fock.sectorMeasure n) f u,Analysis.L2.productFunction volume (Fock.sectorMeasure n) g v⟫_ℂ :=
      (splitUnitary n 0).symm.inner_map_map _ _
    _ = ⟪Analysis.L2.tensorEmbedding volume f u,Analysis.L2.tensorEmbedding volume g v⟫_ℂ := by
      rw [← Analysis.L2.productUnitary_tensor,← Analysis.L2.productUnitary_tensor,LinearIsometryEquiv.inner_map_map]
    _ = _ := by rw [← Analysis.L2.contraction_pairing,ccr_contraction_tensor,inner_smul_right]

lemma ccr_raw_annihilation_prepend (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.AmbientSector n) :
    kernelAnnihilationRaw (scalarSmearingKernel f) n (prependProduct n g u) = ⟪f,g⟫_ℂ • u := by
  apply ext_inner_left ℂ
  intro v
  rw [← kernelRaw_pairing,scalarSmearingKernelCreationRaw,ccr_prepend_inner,inner_smul_right]

def ccrAnnihilationCutoffInput (f : _root_.Fock.OneParticleSpace) (m : ℕ) (u : _root_.Fock.Space) : (smearedAnnihilation f).domain :=
  ⟨lp.truncation _root_.Fock.Sector (m+1) u,finiteSector_le_annihilation
    (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f)) (Analysis.HilbertSum.sectorCutoff_mem_finiteSectorDomain _root_.Fock.Sector (m+1) u)⟩

lemma ccrAnnihilationCutoff_value (f : _root_.Fock.OneParticleSpace) (m : ℕ) (u : (smearedAnnihilation f).domain) :
    smearedAnnihilation f (ccrAnnihilationCutoffInput f m u.val) = lp.truncation _root_.Fock.Sector m (smearedAnnihilation f u) :=
  maximalSectorAnnihilation_cutoff_succ (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f)) m u

lemma ccrAnnihilationCutoff_graph_tendsto (f : _root_.Fock.OneParticleSpace) (u : (smearedAnnihilation f).domain) :
    Tendsto (fun m => ((ccrAnnihilationCutoffInput f m u.val).val,
      smearedAnnihilation f (ccrAnnihilationCutoffInput f m u.val))) atTop (𝓝 (u.val,smearedAnnihilation f u)) := by
  have hx : Tendsto (fun m => (ccrAnnihilationCutoffInput f m u.val).val) atTop (𝓝 u.val) :=
    (lp.truncation_tendsto _root_.Fock.Sector u.val).comp (tendsto_add_atTop_nat 1)
  have hy : Tendsto (fun m => smearedAnnihilation f (ccrAnnihilationCutoffInput f m u.val)) atTop
      (𝓝 (smearedAnnihilation f u)) := by
    simp_rw [ccrAnnihilationCutoff_value]
    exact lp.truncation_tendsto _root_.Fock.Sector _
  exact hx.prodMk_nhds hy

def ccrTwoOutput (b c : Bool) (f g : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) : _root_.Fock.Space :=
  (ordinaryWeightedChoice b f 0 le_rfl (ordinaryRootToZero (ordinaryTwoMiddle c g u))).val

lemma ccrTwoOutput_graph (b c : Bool) (f g : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    ∃ w : _root_.Fock.Space, (u.val,w) ∈ (sectorFieldChoice ordinarySectorKernel c (scalarSmearingKernel g)).graph ∧
      (w,ccrTwoOutput b c f g u) ∈ (sectorFieldChoice ordinarySectorKernel b (scalarSmearingKernel f)).graph := by
  refine ⟨(ordinaryTwoMiddle c g u).val,?_,?_⟩
  · exact sectorWeightedChoice_graph ordinarySectorKernel c (scalarSmearingKernel g) (1/2) (by norm_num) (ordinaryTwoInput u)
  · exact sectorWeightedChoice_graph ordinarySectorKernel b (scalarSmearingKernel f) 0 le_rfl
      (ordinaryRootToZero (ordinaryTwoMiddle c g u))

def ccrNumberInput (u : _root_.Fock.number.domain) : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain :=
  ⟨u.val,ordinaryNumber_shiftedOne_domain ▸ u.property⟩

lemma ccr_tensor_prepend (n : ℕ) (h : Fin (n+1) → _root_.Fock.OneParticleSpace) :
    prependProduct n (h 0) (rawTensor n (fun i => h i.succ)) = rawTensor (n+1) h := by
  apply (splitUnitary n 0).injective
  change splitUnitary n 0 ((splitUnitary n 0).symm
    (Analysis.L2.productFunction volume (Fock.sectorMeasure n) (h 0) (rawTensor n (fun i => h i.succ)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,rawTensor_split]

lemma ccr_raw_annihilation_tensor (n : ℕ) (f : _root_.Fock.OneParticleSpace) (h : Fin (n+1) → _root_.Fock.OneParticleSpace) :
    kernelAnnihilationRaw (scalarSmearingKernel f) n (rawTensor (n+1) h) =
      ⟪f,h 0⟫_ℂ • rawTensor n (fun i => h i.succ) := by
  rw [← ccr_tensor_prepend,ccr_raw_annihilation_prepend]

lemma ccr_raw_annihilation_tensor_swap (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (h : Fin (n+2) → _root_.Fock.OneParticleSpace) :
    kernelAnnihilationRaw (scalarSmearingKernel f) n
      (kernelAnnihilationRaw (scalarSmearingKernel g) (n+1) (rawTensor (n+2) h)) =
    kernelAnnihilationRaw (scalarSmearingKernel g) n
      (kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
        (rawTensor (n+2) (Fin.cons (h 1) (Fin.cons (h 0) (fun i => h i.succ.succ))))) := by
  simp only [ccr_raw_annihilation_tensor,map_smul,Fin.cons_zero,Fin.cons_succ]
  rw [smul_smul,smul_smul,mul_comm]
  rfl

lemma ccr_rawTensor_permutation (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) (τ : Equiv.Perm (Fin n)) :
    Fock.permutation n τ (rawTensor n f) = rawTensor n (fun i => f (τ.symm i)) := by
  apply Lp.ext
  filter_upwards [Fock.permutation_ae n τ (rawTensor n f),
    (Fock.permute_preserving n τ).quasiMeasurePreserving.ae (rawTensor_ae n f),
    rawTensor_ae n (fun i => f (τ.symm i))] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [rawTensorRep,Fock.permute_apply]
  exact Fintype.prod_equiv τ _ _ (fun i => by simp)

lemma ccr_raw_annihilation_swap_map (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.AmbientSector (n+2)) :
    kernelAnnihilationRaw (scalarSmearingKernel f) n (kernelAnnihilationRaw (scalarSmearingKernel g) (n+1) u) =
      kernelAnnihilationRaw (scalarSmearingKernel g) n (kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
        (Fock.permutation (n+2) (Equiv.swap 0 1) u)) := by
  let A := (kernelAnnihilationRaw (scalarSmearingKernel f) n).comp
    (kernelAnnihilationRaw (scalarSmearingKernel g) (n+1))
  let B := ((kernelAnnihilationRaw (scalarSmearingKernel g) n).comp
    (kernelAnnihilationRaw (scalarSmearingKernel f) (n+1))).comp
      (Fock.permutation (n+2) (Equiv.swap 0 1)).toContinuousLinearMap
  have hker : LinearMap.ker (A-B).toLinearMap = ⊤ := by
    apply rawTensor_dense_criterion (n+2) _ (A-B).isClosed_ker
    intro h
    change A (rawTensor (n+2) h)-B (rawTensor (n+2) h) = 0
    apply sub_eq_zero.mpr
    change kernelAnnihilationRaw (scalarSmearingKernel f) n
      (kernelAnnihilationRaw (scalarSmearingKernel g) (n+1) (rawTensor (n+2) h)) =
      kernelAnnihilationRaw (scalarSmearingKernel g) n
      (kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
        (Fock.permutation (n+2) (Equiv.swap 0 1) (rawTensor (n+2) h)))
    rw [ccr_rawTensor_permutation]
    have he : (fun i => h ((Equiv.swap (0 : Fin (n+2)) 1).symm i)) =
        Fin.cons (h 1) (Fin.cons (h 0) (fun i => h i.succ.succ)) := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simp
      · simp
      · simp only [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _ : k.succ.succ ≠ (0 : Fin (n+2)))
          (by intro he; exact Fin.succ_ne_zero k ((Fin.succ_injective (n+1)) (he.trans (by rfl))) : k.succ.succ ≠ (1 : Fin (n+2))),Fin.cons_succ]
    rw [he]
    exact ccr_raw_annihilation_tensor_swap n f g h
  have hu : u ∈ LinearMap.ker (A-B).toLinearMap := by rw [hker]; trivial
  exact sub_eq_zero.mp hu

lemma ccr_raw_annihilation_commute_fixed (n : ℕ) (f g : _root_.Fock.OneParticleSpace)
    (u : kernelFixed (E := ℂ) (n+2)) :
    kernelAnnihilationRaw (scalarSmearingKernel f) n
      (kernelAnnihilationRaw (scalarSmearingKernel g) (n+1) u) =
    kernelAnnihilationRaw (scalarSmearingKernel g) n
      (kernelAnnihilationRaw (scalarSmearingKernel f) (n+1) u) := by
  have h := ccr_raw_annihilation_swap_map n f g u
  have hu := (mem_kernelFixed (n+2) u.val).mp u.property (Equiv.swap 0 1)
  rw [scalarSmearingKernelPermutation] at hu
  rw [hu] at h
  exact h

lemma ccr_kernel_annihilation_commute (n : ℕ) (f g : _root_.Fock.OneParticleSpace)
    (u : kernelFixed (E := ℂ) (n+2)) :
    kernelAnnihilation (scalarSmearingKernel f) n (kernelAnnihilation (scalarSmearingKernel g) (n+1) u) =
    kernelAnnihilation (scalarSmearingKernel g) n (kernelAnnihilation (scalarSmearingKernel f) (n+1) u) := by
  apply Subtype.ext
  simp only [kernelAnnihilation_value,map_smul]
  rw [ccr_raw_annihilation_commute_fixed]

lemma ccr_sector_annihilation_commute (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.Sector (n+2)) :
    sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n
      (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel g) (n+1) u) =
    sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel g) n
      (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) (n+1) u) := by
  apply (ordinarySectorKernel n).injective
  simp only [sectorAnnihilation,ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply]
  exact ccr_kernel_annihilation_commute n f g (ordinarySectorKernel (n+2) u)

lemma ccr_annihilation_graph_coordinate (f : _root_.Fock.OneParticleSpace) (x y : _root_.Fock.Space)
    (hg : (x,y) ∈ (smearedAnnihilation f).graph) (n : ℕ) :
    y n = sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n (x (n+1)) := by
  obtain ⟨u,hu,hy⟩ := (smearedAnnihilation f).mem_graph_iff.mp hg
  have hx : u.val = x := hu
  calc
    y n = smearedAnnihilation f u n := congrArg (fun z : _root_.Fock.Space => z n) hy.symm
    _ = _ := by rw [smearedAnnihilation_apply,hx]

lemma ccrTwoOutput_annihilation_coordinate (f g : _root_.Fock.OneParticleSpace)
    (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) (n : ℕ) :
    ccrTwoOutput false false f g u n =
      sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n
        (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel g) (n+1) (u.val (n+2))) := by
  obtain ⟨w,hw,hz⟩ := ccrTwoOutput_graph false false f g u
  change (u.val,w) ∈ (smearedAnnihilation g).graph at hw
  change (w,ccrTwoOutput false false f g u) ∈ (smearedAnnihilation f).graph at hz
  rw [ccr_annihilation_graph_coordinate f _ _ hz n,
    ccr_annihilation_graph_coordinate g _ _ hw (n+1)]

set_option backward.isDefEq.respectTransparency.types false in
lemma ccrTwoOutput_annihilation_commute (f g : _root_.Fock.OneParticleSpace)
    (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    ccrTwoOutput false false f g u = ccrTwoOutput false false g f u := by
  apply lp.ext
  funext n
  rw [ccrTwoOutput_annihilation_coordinate,ccrTwoOutput_annihilation_coordinate]
  exact ccr_sector_annihilation_commute n f g (u.val (n+2))

lemma ccr_creation_graph_zero (f : _root_.Fock.OneParticleSpace) (x y : _root_.Fock.Space)
    (hg : (x,y) ∈ (smearedCreation f).graph) : y 0 = 0 := by
  obtain ⟨u,hu,hy⟩ := (smearedCreation f).mem_graph_iff.mp hg
  have he : (smearedCreation f u : _root_.Fock.Space) = y := hy
  exact (congrArg (fun v : _root_.Fock.Space => v 0) he).symm.trans (smearedCreation_zero f u)

lemma ccr_creation_graph_coordinate (f : _root_.Fock.OneParticleSpace) (x y : _root_.Fock.Space)
    (hg : (x,y) ∈ (smearedCreation f).graph) (n : ℕ) :
    y (n+1) = sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n (x n) := by
  obtain ⟨u,hu,hy⟩ := (smearedCreation f).mem_graph_iff.mp hg
  have hx : u.val = x := hu
  calc
    y (n+1) = smearedCreation f u (n+1) := congrArg (fun z : _root_.Fock.Space => z (n+1)) hy.symm
    _ = _ := by rw [smearedCreation_succ,hx]

lemma ccr_raw_swap_prepend (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.AmbientSector (n+1)) :
    kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
      (Fock.permutation (n+2) (Equiv.swap 0 1) (kernelCreationRaw (scalarSmearingKernel g) (n+1) u)) =
    kernelCreationRaw (scalarSmearingKernel g) n (kernelAnnihilationRaw (scalarSmearingKernel f) n u) := by
  let A := ((kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)).comp
    (Fock.permutation (n+2) (Equiv.swap 0 1)).toContinuousLinearMap).comp
    (kernelCreationRaw (scalarSmearingKernel g) (n+1))
  let B := (kernelCreationRaw (scalarSmearingKernel g) n).comp
    (kernelAnnihilationRaw (scalarSmearingKernel f) n)
  have hk : LinearMap.ker (A-B).toLinearMap = ⊤ := by
    apply rawTensor_dense_criterion (n+1) _ (A-B).isClosed_ker
    intro h
    change A (rawTensor (n+1) h)-B (rawTensor (n+1) h) = 0
    apply sub_eq_zero.mpr
    change kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
      (Fock.permutation (n+2) (Equiv.swap 0 1)
        (kernelCreationRaw (scalarSmearingKernel g) (n+1) (rawTensor (n+1) h))) =
      kernelCreationRaw (scalarSmearingKernel g) n (kernelAnnihilationRaw (scalarSmearingKernel f) n (rawTensor (n+1) h))
    rw [scalarSmearingKernelCreationRaw,creationPrepend_tensor,rawTensor_permutation]
    have he : (fun i : Fin (n+2) => (Fin.cons g h : Fin (n+2) → _root_.Fock.OneParticleSpace) ((Equiv.swap (0 : Fin (n+2)) 1).symm i)) =
        (Fin.cons (h 0) (Fin.cons g (fun i : Fin n => h i.succ)) : Fin (n+2) → _root_.Fock.OneParticleSpace) := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simp
      · simp
      · simp only [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _ : k.succ.succ ≠ (0 : Fin (n+2)))
          (by intro he; exact Fin.succ_ne_zero k ((Fin.succ_injective (n+1)) (he.trans (by rfl))) : k.succ.succ ≠ (1 : Fin (n+2))),Fin.cons_succ]
    rw [he,ccr_raw_annihilation_tensor,ccr_raw_annihilation_tensor,map_smul,
      scalarSmearingKernelCreationRaw,creationPrepend_tensor]
    simp only [Fin.cons_zero,Fin.cons_succ]
  have hu : u ∈ LinearMap.ker (A-B).toLinearMap := hk ▸ Submodule.mem_top
  exact sub_eq_zero.mp hu

lemma ccr_raw_swap_prepend_succ (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.AmbientSector (n+1))
    (hu : u ∈ Fock.symmetricSector (n+1)) (j : Fin (n+1)) :
    kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
      (Fock.permutation (n+2) (swapZero (n+1) j.succ)
        (kernelCreationRaw (scalarSmearingKernel g) (n+1) u)) =
    Fock.permutation (n+1) (swapZero n j)
      (kernelCreationRaw (scalarSmearingKernel g) n (kernelAnnihilationRaw (scalarSmearingKernel f) n u)) := by
  let τ := swapZero n j
  let H := extendSpectator (n+1) τ
  have h₀ : (H : Equiv.Perm (Fin (n+2))) 0 = 0 := H.property
  have h₁ : (H : Equiv.Perm (Fin (n+2))) 1 = j.succ := by
    change (extendSpectator (n+1) τ : Equiv.Perm (Fin (n+2))) (Fin.succ (0:Fin (n+1))) = _
    rw [extendSpectator_succ]
    exact congrArg Fin.succ (swapZero_zero n j)
  have ht : (H : Equiv.Perm (Fin (n+2))) * Equiv.swap 0 1 =
      swapZero (n+1) j.succ * (H : Equiv.Perm (Fin (n+2))) := by
    have h := Equiv.mul_swap_eq_swap_mul (H : Equiv.Perm (Fin (n+2))) 0 1
    rw [h₀,h₁] at h
    exact h
  have hv : Fock.permutation (n+2) H (kernelCreationRaw (scalarSmearingKernel g) (n+1) u) =
      kernelCreationRaw (scalarSmearingKernel g) (n+1) u := by
    rw [creationRaw_ordinary_spectator]
    have he := hu τ
    exact congrArg (kernelCreationRaw (scalarSmearingKernel g) (n+1)) he
  have hp : Fock.permutation (n+2) (swapZero (n+1) j.succ)
      (kernelCreationRaw (scalarSmearingKernel g) (n+1) u) =
      Fock.permutation (n+2) H (Fock.permutation (n+2) (Equiv.swap 0 1)
        (kernelCreationRaw (scalarSmearingKernel g) (n+1) u)) := by
    rw [permutationL2_comp,ht,← permutationL2_comp,hv]
  rw [hp]
  have hs := kernelAnnihilation_spectator (scalarSmearingKernel f) (n+1) τ
    (Fock.permutation (n+2) (Equiv.swap 0 1) (kernelCreationRaw (scalarSmearingKernel g) (n+1) u))
  rw [scalarSmearingKernelPermutation,scalarSmearingKernelPermutation] at hs
  rw [hs,ccr_raw_swap_prepend]

lemma ccr_raw_mixed_sum (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.AmbientSector (n+1))
    (hu : u ∈ Fock.symmetricSector (n+1)) :
    (∑ j : Fin (n+2), kernelAnnihilationRaw (scalarSmearingKernel f) (n+1)
      (Fock.permutation (n+2) (swapZero (n+1) j)
        (kernelCreationRaw (scalarSmearingKernel g) (n+1) u))) =
    ⟪f,g⟫_ℂ • u + ∑ j : Fin (n+1), Fock.permutation (n+1) (swapZero n j)
      (kernelCreationRaw (scalarSmearingKernel g) n (kernelAnnihilationRaw (scalarSmearingKernel f) n u)) := by
  rw [Fin.sum_univ_succ]
  have hz : swapZero (n+1) (0:Fin (n+2)) = 1 := Equiv.swap_self 0
  rw [hz, permutationL2_one, scalarSmearingKernelCreationRaw, ccr_raw_annihilation_prepend]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← scalarSmearingKernelCreationRaw]
  exact ccr_raw_swap_prepend_succ n f g u hu j

lemma ccr_creation_average_cancel (n : ℕ) (g : _root_.Fock.OneParticleSpace) (v : _root_.Fock.AmbientSector n)
    (hv : v ∈ Fock.symmetricSector n) :
    (Real.sqrt (n+1:ℕ):ℂ) • creationAverage n g v =
      ∑ j : Fin (n+1), Fock.permutation (n+1) (swapZero n j)
        (kernelCreationRaw (scalarSmearingKernel g) n v) := by
  rw [creationAverage_sum n g v hv, smul_smul]
  have hs : (Real.sqrt (n+1:ℕ):ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < ((n+1:ℕ):ℝ))))
  rw [mul_inv_cancel₀ hs,one_smul]
  simp only [scalarSmearingKernelCreationRaw]

set_option backward.isDefEq.respectTransparency.types false in
lemma ccr_kernel_mixed_pos (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : kernelFixed (E := ℂ) (n+1)) :
    kernelAnnihilation (scalarSmearingKernel f) (n+1) (kernelCreation (scalarSmearingKernel g) (n+1) u) =
      ⟪f,g⟫_ℂ • u + kernelCreation (scalarSmearingKernel g) n (kernelAnnihilation (scalarSmearingKernel f) n u) := by
  have hu : (u : _root_.Fock.AmbientSector (n+1)) ∈ Fock.symmetricSector (n+1) :=
    (scalarSmearingKernelFixed_iff (n+1) _).mp u.property
  have ha : kernelAnnihilationRaw (scalarSmearingKernel f) n u ∈ Fock.symmetricSector n :=
    (scalarSmearingKernelFixed_iff n _).mp (kernelAnnihilationRaw_mem (scalarSmearingKernel f) n u u.property)
  have hc : (kernelCreation (scalarSmearingKernel g) (n+1) u : _root_.Fock.AmbientSector (n+2)) =
      creationAverage (n+1) g (u : _root_.Fock.AmbientSector (n+1)) := by
    rw [kernelCreation_value,scalarSmearingKernelSymmetrizer,scalarSmearingKernelCreationRaw]
    rfl
  apply Subtype.ext
  rw [kernelAnnihilation_value,hc,creationAverage_sum (n+1) g (u : _root_.Fock.AmbientSector (n+1)) hu,map_smul,map_sum,smul_smul]
  have hs : (Real.sqrt (n+2:ℕ):ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < ((n+2:ℕ):ℝ))))
  rw [mul_inv_cancel₀ hs,one_smul]
  simp_rw [← scalarSmearingKernelCreationRaw]
  rw [ccr_raw_mixed_sum n f g (u : _root_.Fock.AmbientSector (n+1)) hu]
  change ⟪f,g⟫_ℂ • (u : _root_.Fock.AmbientSector (n+1)) + _ =
    ⟪f,g⟫_ℂ • (u : _root_.Fock.AmbientSector (n+1)) +
      (kernelCreation (scalarSmearingKernel g) n (kernelAnnihilation (scalarSmearingKernel f) n u) : _root_.Fock.AmbientSector (n+1))
  congr 1
  rw [← ccr_creation_average_cancel n g _ ha]
  rw [kernelCreation_value,kernelAnnihilation_value,map_smul,map_smul,scalarSmearingKernelSymmetrizer,
    scalarSmearingKernelCreationRaw]
  unfold creationAverage
  simp only [smul_smul]

lemma ccr_sector_mixed_pos (n : ℕ) (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.Sector (n+1)) :
    sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) (n+1)
      (sectorCreation ordinarySectorKernel (scalarSmearingKernel g) (n+1) u) =
    ⟪f,g⟫_ℂ • u + sectorCreation ordinarySectorKernel (scalarSmearingKernel g) n
      (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n u) := by
  apply (ordinarySectorKernel (n+1)).injective
  simp only [sectorAnnihilation,sectorCreation,ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply,map_add,map_smul]
  exact ccr_kernel_mixed_pos n f g (ordinarySectorKernel (n+1) u)

lemma ccrTwoOutput_AC_coordinate (f g : _root_.Fock.OneParticleSpace)
    (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) (n : ℕ) :
    ccrTwoOutput false true f g u n =
      sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n
        (sectorCreation ordinarySectorKernel (scalarSmearingKernel g) n (u.val n)) := by
  obtain ⟨w,hw,hz⟩ := ccrTwoOutput_graph false true f g u
  change (u.val,w) ∈ (smearedCreation g).graph at hw
  change (w,ccrTwoOutput false true f g u) ∈ (smearedAnnihilation f).graph at hz
  rw [ccr_annihilation_graph_coordinate f _ _ hz n,ccr_creation_graph_coordinate g _ _ hw n]

lemma ccrTwoOutput_CA_zero (f g : _root_.Fock.OneParticleSpace)
    (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) : ccrTwoOutput true false f g u 0 = 0 := by
  obtain ⟨w,hw,hz⟩ := ccrTwoOutput_graph true false f g u
  exact ccr_creation_graph_zero f _ _ hz

lemma ccrTwoOutput_CA_coordinate (f g : _root_.Fock.OneParticleSpace)
    (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) (n : ℕ) :
    ccrTwoOutput true false f g u (n+1) =
      sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n
        (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel g) n (u.val (n+1))) := by
  obtain ⟨w,hw,hz⟩ := ccrTwoOutput_graph true false f g u
  change (u.val,w) ∈ (smearedAnnihilation g).graph at hw
  change (w,ccrTwoOutput true false f g u) ∈ (smearedCreation f).graph at hz
  rw [ccr_creation_graph_coordinate f _ _ hz n,ccr_annihilation_graph_coordinate g _ _ hw n]

set_option backward.isDefEq.respectTransparency.types false in
lemma ccrTwoOutput_mixed (f g : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    ccrTwoOutput false true f g u = ⟪f,g⟫_ℂ • u.val + ccrTwoOutput true false g f u := by
  apply lp.ext
  funext j
  cases j with
  | zero =>
    change ccrTwoOutput false true f g u 0 = ⟪f,g⟫_ℂ • u.val 0 + ccrTwoOutput true false g f u 0
    rw [ccrTwoOutput_AC_coordinate,ccrTwoOutput_CA_zero,add_zero]
    exact ccr_ordinary_vacuum f g (u.val 0)
  | succ n =>
    change ccrTwoOutput false true f g u (n+1) = ⟪f,g⟫_ℂ • u.val (n+1) + ccrTwoOutput true false g f u (n+1)
    rw [ccrTwoOutput_AC_coordinate,ccrTwoOutput_CA_coordinate]
    exact ccr_sector_mixed_pos n f g (u.val (n+1))

lemma ccr_graph_pair_creation (f : _root_.Fock.OneParticleSpace) (u c v a : _root_.Fock.Space)
    (hc : (u,c) ∈ (smearedCreation f).graph)
    (ha : (v,a) ∈ (smearedAnnihilation f).graph) : ⟪c,v⟫_ℂ = ⟪u,a⟫_ℂ := by
  obtain ⟨x,hx,hc⟩ := (smearedCreation f).mem_graph_iff.mp hc
  obtain ⟨y,hy,ha⟩ := (smearedAnnihilation f).mem_graph_iff.mp ha
  have h := creation_annihilation_pairing
    (sectorCreation ordinarySectorKernel (scalarSmearingKernel f))
    (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f))
    (sectorCreation_pairing ordinarySectorKernel (scalarSmearingKernel f)) x y
  have hx' : (x : _root_.Fock.Space) = u := hx
  have hy' : (y : _root_.Fock.Space) = v := hy
  have hc' : smearedCreation f x = c := hc
  have ha' : smearedAnnihilation f y = a := ha
  change ⟪smearedCreation f x,(y : _root_.Fock.Space)⟫_ℂ = ⟪(x : _root_.Fock.Space),smearedAnnihilation f y⟫_ℂ at h
  simpa only [hx',hy',hc',ha'] using h

lemma ccr_graph_pair_annihilation (f : _root_.Fock.OneParticleSpace) (u a v c : _root_.Fock.Space)
    (ha : (u,a) ∈ (smearedAnnihilation f).graph)
    (hc : (v,c) ∈ (smearedCreation f).graph) : ⟪a,v⟫_ℂ = ⟪u,c⟫_ℂ := by
  have h := ccr_graph_pair_creation f v c u a hc ha
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h.symm

lemma ccr_norm_of_graphs (f : _root_.Fock.OneParticleSpace) (u c a ac ca : _root_.Fock.Space)
    (hc : (u,c) ∈ (smearedCreation f).graph)
    (ha : (u,a) ∈ (smearedAnnihilation f).graph)
    (hac : (c,ac) ∈ (smearedAnnihilation f).graph)
    (hca : (a,ca) ∈ (smearedCreation f).graph)
    (hmix : ac = ca + ((‖f‖^2:ℝ):ℂ) • u) :
    ‖c‖^2 = ‖a‖^2 + ‖f‖^2*‖u‖^2 := by
  have hC := ccr_graph_pair_creation f u c c ac hc hac
  have hA := ccr_graph_pair_annihilation f u a a ca ha hca
  calc
    ‖c‖^2 = RCLike.re ⟪c,c⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) c
    _ = RCLike.re ⟪u,ac⟫_ℂ := congrArg (fun z : ℂ => RCLike.re z) hC
    _ = RCLike.re ⟪u,ca⟫_ℂ + ‖f‖^2 * RCLike.re ⟪u,u⟫_ℂ := by
      rw [hmix,inner_add_right,inner_smul_right,map_add]
      congr 1
      exact RCLike.re_ofReal_mul (K := ℂ) (‖f‖^2) ⟪u,u⟫_ℂ
    _ = ‖a‖^2 + ‖f‖^2*‖u‖^2 := by
      rw [← hA, ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]

def ccrFiniteCreationInput (f : _root_.Fock.OneParticleSpace) : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector →ₗ[ℂ] (smearedCreation f).domain :=
  Submodule.inclusion (finiteSector_le_creation (sectorCreation ordinarySectorKernel (scalarSmearingKernel f)))

def ccrFiniteAnnihilationInput (f : _root_.Fock.OneParticleSpace) : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector →ₗ[ℂ] (smearedAnnihilation f).domain :=
  Submodule.inclusion (finiteSector_le_annihilation (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f)))

def ccrFiniteCreationOutput (f : _root_.Fock.OneParticleSpace) : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector →ₗ[ℂ] _root_.Fock.Space :=
  (smearedCreation f).toFun.comp (ccrFiniteCreationInput f)

def ccrFiniteAnnihilationOutput (f : _root_.Fock.OneParticleSpace) : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector →ₗ[ℂ] _root_.Fock.Space :=
  (smearedAnnihilation f).toFun.comp (ccrFiniteAnnihilationInput f)

lemma ccr_domains_forward_from_finite (f : _root_.Fock.OneParticleSpace)
    (hfin : ∀ v : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector,
      ‖ccrFiniteCreationOutput f v‖^2 = ‖ccrFiniteAnnihilationOutput f v‖^2+‖f‖^2*‖(v:_root_.Fock.Space)‖^2)
    (u : (smearedAnnihilation f).domain) :
    ∃ h : (u:_root_.Fock.Space) ∈ (smearedCreation f).domain,
      ‖smearedCreation f ⟨u,h⟩‖^2 = ‖smearedAnnihilation f u‖^2+‖f‖^2*‖(u:_root_.Fock.Space)‖^2 := by
  let v : ℕ → Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector := fun m =>
    ⟨lp.truncation _root_.Fock.Sector (m+1) u.val,Analysis.HilbertSum.sectorCutoff_mem_finiteSectorDomain _root_.Fock.Sector (m+1) u.val⟩
  let x : ℕ → _root_.Fock.Space := fun m => (v m).val
  let y := fun m => ccrFiniteCreationOutput f (v m)
  let z := fun m => ccrFiniteAnnihilationOutput f (v m)
  have hx : Tendsto x atTop (𝓝 u.val) :=
    (lp.truncation_tendsto _root_.Fock.Sector u.val).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto z atTop (𝓝 (smearedAnnihilation f u)) := by
    exact (continuous_snd.tendsto (u.val,smearedAnnihilation f u)).comp (ccrAnnihilationCutoff_graph_tendsto f u)
  have hg (m : ℕ) : (x m,y m) ∈ (smearedCreation f).graph :=
    (smearedCreation f).mem_graph_iff.mpr ⟨ccrFiniteCreationInput f (v m),rfl,rfl⟩
  have hn (m : ℕ) : ‖y m‖^2 = ‖z m‖^2+‖f‖^2*‖x m‖^2 := hfin (v m)
  have hd (m k : ℕ) : ‖y m-y k‖^2 = ‖z m-z k‖^2+‖f‖^2*‖x m-x k‖^2 := by
    simpa only [map_sub, Submodule.coe_sub] using hfin (v m-v k)
  obtain ⟨b,hb,hgraph,hnorm⟩ := ccr_closed_norm_completion (smearedCreation f)
    (smearedCreation_closed f) x y z u.val (smearedAnnihilation f u) hx hz hg ‖f‖ (norm_nonneg _) hd hn
  obtain ⟨w,hw,hb⟩ := (smearedCreation f).mem_graph_iff.mp hgraph
  have hw' : w.val = u.val := hw
  have hm : u.val ∈ (smearedCreation f).domain := hw' ▸ w.property
  refine ⟨hm,?_⟩
  have he : w = (⟨u.val,hm⟩ : (smearedCreation f).domain) := Subtype.ext hw'
  rw [he] at hb
  have hb' : smearedCreation f ⟨u.val,hm⟩ = b := hb
  simpa only [hb'] using hnorm

def ccrOneOutput (b : Bool) (f : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) : _root_.Fock.Space :=
  (ordinaryTwoMiddle b f u).val

lemma ccrOneOutput_graph (b : Bool) (f : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    (u.val,ccrOneOutput b f u) ∈ (sectorFieldChoice ordinarySectorKernel b (scalarSmearingKernel f)).graph :=
  sectorWeightedChoice_graph ordinarySectorKernel b (scalarSmearingKernel f) (1/2) (by norm_num) (ordinaryTwoInput u)

lemma ccrTwoOutput_outer_graph (b c : Bool) (f g : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    (ccrOneOutput c g u,ccrTwoOutput b c f g u) ∈
      (sectorFieldChoice ordinarySectorKernel b (scalarSmearingKernel f)).graph :=
  sectorWeightedChoice_graph ordinarySectorKernel b (scalarSmearingKernel f) 0 le_rfl
    (ordinaryRootToZero (ordinaryTwoMiddle c g u))

lemma ccr_norm_on_shifted (f : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    ‖ccrOneOutput true f u‖^2 = ‖ccrOneOutput false f u‖^2+‖f‖^2*‖u.val‖^2 := by
  apply ccr_norm_of_graphs f u.val (ccrOneOutput true f u) (ccrOneOutput false f u)
    (ccrTwoOutput false true f f u) (ccrTwoOutput true false f f u)
  · exact ccrOneOutput_graph true f u
  · exact ccrOneOutput_graph false f u
  · exact ccrTwoOutput_outer_graph false true f f u
  · exact ccrTwoOutput_outer_graph true false f f u
  · have hf : ⟪f,f⟫_ℂ = ((‖f‖^2:ℝ):ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (RCLike.ofReal_pow (K := ℂ) ‖f‖ 2).symm
    rw [ccrTwoOutput_mixed,hf,add_comm]

def ccrFiniteNumberInput (v : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector) : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain :=
  ⟨v.val,Analysis.HilbertSum.finiteSectorDomain_le _root_.Fock.Sector (fun n => ((n:ℝ)+1)^1) v.property⟩

lemma ccr_finite_norm (f : _root_.Fock.OneParticleSpace) (v : Analysis.HilbertSum.finiteSectorDomain _root_.Fock.Sector) :
    ‖ccrFiniteCreationOutput f v‖^2 = ‖ccrFiniteAnnihilationOutput f v‖^2+‖f‖^2*‖(v:_root_.Fock.Space)‖^2 := by
  have hc : ccrFiniteCreationOutput f v = ccrOneOutput true f (ccrFiniteNumberInput v) := by
    apply (smearedCreation f).mem_graph_snd_inj _ (ccrOneOutput_graph true f (ccrFiniteNumberInput v)) rfl
    exact (smearedCreation f).mem_graph_iff.mpr ⟨ccrFiniteCreationInput f v,rfl,rfl⟩
  have ha : ccrFiniteAnnihilationOutput f v = ccrOneOutput false f (ccrFiniteNumberInput v) := by
    apply (smearedAnnihilation f).mem_graph_snd_inj _ (ccrOneOutput_graph false f (ccrFiniteNumberInput v)) rfl
    exact (smearedAnnihilation f).mem_graph_iff.mpr ⟨ccrFiniteAnnihilationInput f v,rfl,rfl⟩
  rw [hc,ha]
  exact ccr_norm_on_shifted f (ccrFiniteNumberInput v)

lemma ordinaryCreation_norm_identity (f : _root_.Fock.OneParticleSpace) (u : (smearedAnnihilation f).domain)
    (hc : u.val ∈ (smearedCreation f).domain) :
    ‖smearedCreation f ⟨u.val,hc⟩‖^2 = ‖smearedAnnihilation f u‖^2+‖f‖^2*‖u.val‖^2 := by
  obtain ⟨h,hn⟩ := ccr_domains_forward_from_finite f (ccr_finite_norm f) u
  exact hn

lemma ordinaryCCR_mixed_graphs (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.number.domain) :
    ∃ c a ac ca : _root_.Fock.Space,
      (u.val,c) ∈ (smearedCreation g).graph ∧
      (u.val,a) ∈ (smearedAnnihilation f).graph ∧
      (c,ac) ∈ (smearedAnnihilation f).graph ∧
      (a,ca) ∈ (smearedCreation g).graph ∧ ac-ca = ⟪f,g⟫_ℂ • u.val := by
  let v := ccrNumberInput u
  refine ⟨ccrOneOutput true g v,ccrOneOutput false f v,
    ccrTwoOutput false true f g v,ccrTwoOutput true false g f v,
    ccrOneOutput_graph true g v,ccrOneOutput_graph false f v,
    ccrTwoOutput_outer_graph false true f g v,ccrTwoOutput_outer_graph true false g f v,?_⟩
  exact sub_eq_iff_eq_add.mpr (ccrTwoOutput_mixed f g v)

lemma ordinaryCCR_annihilation_graphs (f g : _root_.Fock.OneParticleSpace) (u : _root_.Fock.number.domain) :
    ∃ a b ab ba : _root_.Fock.Space,
      (u.val,a) ∈ (smearedAnnihilation g).graph ∧
      (u.val,b) ∈ (smearedAnnihilation f).graph ∧
      (a,ab) ∈ (smearedAnnihilation f).graph ∧
      (b,ba) ∈ (smearedAnnihilation g).graph ∧ ab = ba := by
  let v := ccrNumberInput u
  exact ⟨ccrOneOutput false g v,ccrOneOutput false f v,
    ccrTwoOutput false false f g v,ccrTwoOutput false false g f v,
    ccrOneOutput_graph false g v,ccrOneOutput_graph false f v,
    ccrTwoOutput_outer_graph false false f g v,ccrTwoOutput_outer_graph false false g f v,
    ccrTwoOutput_annihilation_commute f g v⟩

end WeakCoupling.Fock
